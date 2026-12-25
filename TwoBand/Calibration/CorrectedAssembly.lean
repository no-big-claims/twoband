import TwoBand.Calibration.CorrectedRun
import TwoBand.Calibration.SplitSchedule
import TwoBand.Calibration.CorrectedDigits

/-!
# Simultaneous placement with corrected singleton multipliers

All selected places may be arbitrary fresh split places. Each active
run contributes one bounded rational correction, shared by all its
conjugates. After multiplying across a level the correction is coprime
to every selected prime and can be removed exactly from the recurrence.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule

open Real NumberField Finset OAI.NumberTheory.Beal
open scoped Classical

variable {F K : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ θ δ W G ε D : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}

structure CorrectedAssembly (A : F → ℕ → Finset Band) (k L J : ℕ) (bad : Finset ℕ)
    (g : F → 𝓞 K ≃+* 𝓞 K) (σ : Fin e ≃ Gal(K/ℚ)) (M R : ℕ)
    (D θ δ u v τ ξ W G ε : ℝ)
    extends SplitSchedule A k e L J K bad R θ δ u v τ ξ W G ε where
  data : ∀ a, CorrectedRun (q a).toRawSplit (g a.1) σ M R D

/-- The excluded integer M is fixed before the schedule. The correction
and size bounds are chosen before the level count or precision. -/
theorem corrected_common_fillers [IsGalois ℚ K] (h : RawWindows K) (M : ℕ) (hM : 0 < M)
    (A : F → ℕ → Finset Band) (hd : ∀ l i, i ≤ k → PatternInput.Apart (A l i))
    (h0 : ∀ l, A l 0 = ∅) :
    ∃ (R : ℕ) (D θ C δ : ℝ), 0 ≤ D ∧ 0 < θ ∧ θ < C ∧ 0 < δ ∧
      ∀ (bad : Finset ℕ) {e : ℕ} (L J : ℕ) (g : F → 𝓞 K ≃+* 𝓞 K) (σ : Fin e ≃ Gal(K/ℚ))
        (G ε X : ℝ), 0 ≤ G → 0 < ε → 2 * ε < 1 →
        ∃ u v τ ξ W : ℝ, Scales k (slotsNeeded A k e L J) C u v τ ξ W G ε ∧
          X ≤ u / 2 / e ∧ Nonempty (CorrectedAssembly A k L J bad g σ M R D θ δ u v τ ξ W G ε) := by
  obtain ⟨R,D,hD,hr⟩ := corrected_runs K M hM
  obtain ⟨θ,C,δ,hθ,hc,hδ,hz⟩ := split_schedule h A hd h0
  refine ⟨R,D,θ,C,δ,hD,hθ,hc,hδ,?_⟩
  intro bad e L J g σ G ε X hG hε hs
  have he : 0 < e := Nat.zero_lt_of_lt (σ.symm 1).isLt
  obtain ⟨u,v,τ,ξ,W,spec,hx,⟨U⟩⟩ := hz bad R e L J G ε X he hG hε hs
  exact ⟨u,v,τ,ξ,W,spec,hx,⟨⟨U,fun a => Classical.choice
    (hr (U.q a).toRawSplit (g a.1) σ)⟩⟩⟩

namespace CorrectedAssembly
variable (U : CorrectedAssembly A k L J bad g σ M R D θ δ u v τ ξ W G ε)

def mult (mask : F → Prop) (i : RunKey F k e) : 𝓞 K :=
  if mask i.1.1 then (U.data i.1).c i.2 else 1

/-- A single index per run, independent of the number of conjugates. -/
def pairs (F : Type) [Fintype F] (s : Fin (k+1)) : Finset (F × Fin k) :=
  univ ×ˢ (univ.filter fun i : Fin k => s.val ≤ i.val)

def correction (s : Fin (k+1)) (mask : F → Prop) : ℕ :=
  ∏ a ∈ pairs F s, if mask a.1 then (U.data a).N else 1

def primeProduct (s : Fin (k+1)) (mask : F → Prop) : ℕ :=
  (U.Z.p (some s)).v.resPrime.val *
    ∏ a ∈ pairs F s, if mask a.1 then (U.q a).v.resPrime.val else 1

variable (s : Fin (k+1)) (mask : F → Prop)

theorem correction_pos : 0 < U.correction s mask := by
  apply prod_pos
  intro a _
  split
  · exact (U.data a).pos
  · exact one_pos

theorem correction_coprime : (U.correction s mask).Coprime M := by
  apply Nat.coprime_prod_left_iff.mpr
  intro a _
  split
  · exact (U.data a).cop
  · exact Nat.coprime_one_left _

theorem correction_fresh {bad' : Finset ℕ} (q : Fresh K bad' R) :
    (U.correction s mask).Coprime q.v.resPrime.val := by
  apply Nat.coprime_prod_left_iff.mpr
  intro a _
  split
  · exact q.coprime (U.data a).pos (U.data a).le
  · exact Nat.coprime_one_left _

theorem correction_coprime_primes : (U.correction s mask).Coprime (U.primeProduct s mask) := by
  refine Nat.coprime_mul_iff_right.mpr ⟨U.correction_fresh s mask (U.Z.p (some s)),?_⟩
  apply Nat.coprime_prod_right_iff.mpr
  intro a _
  split
  · exact U.correction_fresh s mask (U.q a)
  · exact Nat.coprime_one_right _

theorem correction_le : U.correction s mask ≤ (R+1) ^ (Fintype.card F * k) := by
  have hcard : (pairs F s).card ≤ Fintype.card F * k := by
    rw [pairs,card_product,card_univ]
    exact Nat.mul_le_mul_left _ (card_filter_le _ _ |>.trans_eq
      (card_univ.trans (Fintype.card_fin _)))
  calc
    _ ≤ ∏ _a ∈ pairs F s, (R+1) := by
      apply prod_le_prod
      intro a _
      split
      · exact (U.data a).le.trans (Nat.le_succ _)
      · exact Nat.succ_pos _
    _ = (R+1) ^ (pairs F s).card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) hcard

/-- Each active multiplier divides the step prime times the common
correction of the entire level. -/
theorem mult_dvd {i : RunKey F k e} (hi : i ∈ runSet F k e s.val) :
    U.mult mask i ∣ (((U.q i.1).v.resPrime.val : 𝓞 K) * (U.correction s mask : 𝓞 K)) := by
  rw [mult]
  split
  next ha =>
    have hmem : i.1 ∈ pairs F s := (mem_product.mp hi).1
    have hd : (U.data i.1).N ∣ U.correction s mask := by
      simpa only [correction,ite_eq_left ha] using
        (dvd_prod_of_mem (fun a => if mask a.1 then (U.data a).N else 1) hmem)
    have hd' : ((U.data i.1).N : 𝓞 K) ∣ (U.correction s mask : 𝓞 K) :=
      map_dvd (Nat.castRingHom (𝓞 K)) hd
    have hmul := (U.data i.1).divisor i.2
    rw [Nat.cast_mul] at hmul
    exact hmul.trans (mul_dvd_mul_left _ hd')
  next => exact one_dvd _

/-- The signed rational factor keeps one prime per active run, with
multiplicity, together with the completion prime. -/
theorem whole_product_signed {xs : List (RunKey F k e)} (hn : xs.Nodup)
    (hx : xs.toFinset = runSet F k e s.val) :
    ∃ z : ℤ, z.natAbs = U.primeProduct s mask ∧
      ((U.Z.p (some s)).v.resPrime.val : 𝓞 K) * (xs.map (U.mult mask)).prod =
        (U.correction s mask : 𝓞 K) * (z : 𝓞 K) := by
  choose z hz hc using fun a => (U.data a).product
  let Z (a : F × Fin k) : ℤ := if mask a.1 then z a else 1
  refine ⟨((U.Z.p (some s)).v.resPrime.val : ℤ) * ∏ a ∈ pairs F s, Z a,?_,?_⟩
  · rw [Int.natAbs_mul,Int.natAbs_natCast,primeProduct]
    congr 1
    refine (map_prod Int.natAbsHom Z (pairs F s)).trans (prod_congr rfl fun a _ => ?_)
    change (Z a).natAbs = _
    by_cases h : mask a.1 <;> simp [Z,h,hz]
  · have hprod : (xs.map (U.mult mask)).prod =
        (U.correction s mask : 𝓞 K) * ((∏ a ∈ pairs F s, Z a : ℤ) : 𝓞 K) := by
      rw [← List.prod_toFinset _ hn,hx,runSet,prod_product,correction,
        Nat.cast_prod,Int.cast_prod,← prod_mul_distrib]
      refine prod_congr rfl fun a _ => ?_
      by_cases h : mask a.1
      · simpa only [mult,Z,ite_eq_left h] using hc a
      · simp [mult,Z,h]
    rw [hprod,Int.cast_mul,Int.cast_natCast,mul_left_comm]

/-- A common order for all masks, including the empty mask. -/
theorem ordered_level (l : Fin L) (s : Fin (k+1)) :
    ∃ xs : List (RunKey F k e), xs.Nodup ∧ xs.toFinset = runSet F k e s.val ∧
      xs.length = Fintype.card F * (k-s.val) * e ∧
      xs.Pairwise (fun i j => U.Z.placed.rank l j < U.Z.placed.rank l i) ∧
      ∀ mask, ∃ z : ℤ, z.natAbs = U.primeProduct s mask ∧
        ((U.Z.p (some s)).v.resPrime.val : 𝓞 K) * (xs.map (U.mult mask)).prod =
          (U.correction s mask : 𝓞 K) * (z : 𝓞 K) := by
  obtain ⟨xs,hn,hx,hc,ho⟩ := U.Z.placed.run_order l s.val
  exact ⟨xs,hn,hx,hc,ho,fun mask => U.whole_product_signed s mask hn hx⟩

/-- Run instructions in their given order, followed by completion.
Each digit here is the unscaled term of its update. -/
def instructions (xs : List (RunKey F k e)) (digits : RunKey F k e → 𝓞 K) (d : 𝓞 K) :
    List (𝓞 K × 𝓞 K) :=
  xs.map (fun i => (U.mult mask i, digits i)) ++ [(((U.Z.p (some s)).v.resPrime.val : 𝓞 K), d)]

/-- The completion instruction leaves an integral state after exact
division by the common correction. The signed factor is independent
of both the digits and the initial state. -/
theorem whole_fold_signed {xs : List (RunKey F k e)} (hn : xs.Nodup)
    (hx : xs.toFinset = runSet F k e s.val) :
    ∃ z : ℤ, z.natAbs = U.primeProduct s mask ∧
      ∀ (digits : RunKey F k e → 𝓞 K) (d y : 𝓞 K),
        let ys := U.instructions s mask xs digits d
        correctedFold (U.correction s mask) y ys =
          (U.correction s mask : 𝓞 K) * ((z : 𝓞 K) * y + correctedFold 1 0 ys) ∧
        (correctedFold (R := 𝓞 K) (U.correction s mask) y ys : K) / (U.correction s mask : K) =
          (((z : 𝓞 K) * y + correctedFold 1 0 ys : 𝓞 K) : K) := by
  obtain ⟨z,hz,hp⟩ := U.whole_product_signed s mask hn hx
  refine ⟨z,hz,?_⟩
  intro digits d y ys
  have he : (ys.map Prod.fst).prod = (U.correction s mask : 𝓞 K) * (z : 𝓞 K) := by
    simp only [ys,instructions,List.map_append,List.map_map,Function.comp_def,
      List.map_singleton,List.prod_append,List.prod_singleton]
    rw [mul_comm]
    exact hp
  exact ⟨correctedFold_normalize y ys he,correctedFold_div (U.correction_pos s mask) y ys he⟩

end CorrectedAssembly
end TwoBand.Calibration.Period.Schedule

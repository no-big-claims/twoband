import TwoBand.Calibration.PeriodCompletion

/-!
# Recovering the residue digits in a period step (§7.4)

We use the actual warm model. The cut may contain disconnected frequency
bands. For a finite integral alphabet, a difference in the place ideal
can be read from its floor at all frequencies below the stated scale.
This uses a finite indicator expansion instead of division by p in the
global ring of integers.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration
open Real NumberField Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical

section Readings

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {L : ScaledModel v κ} [L.WindowLaws] {W : World L.series}
    {S : Set ℝ} {T : ℝ} {I : Sector}
    {X : Type} [Fintype X] {x : W.Val (fun _ => X)}

lemma split_log_lower (he : v.e = 1) {c : 𝓞 K} (hc : c ∈ v.asIdeal) (hne : c ≠ 0) :
    Real.log (v.resPrime.val : ℝ) ≤ - Real.log (v.abv (c : K)) := by
  have hh := (v.mem_pow_iff c 1).mp (by simpa using hc)
  simp [FinPlace.step, he] at hh
  have hp := v.abv.pos (show (c : K) ≠ 0 by exact_mod_cast hne)
  have := Real.log_le_log hp hh
  rw [Real.log_inv] at this
  linarith

/-- All bands of a finite union can be read jointly, including overlaps. -/
theorem period_union {J : Type} (s : Finset J) (D : J → Set ℝ)
    (hD : ∀ i ∈ s, IsBand (D i)) {z : W.Val (fun _ => 𝓞 K)}
    (ht : W.Typed I z) (hz : W.At 0 z)
    (h : ∀ i ∈ s, L.RealizesProfile W (.full I) (rise 0 T (D i)) z) :
    IsBand (⋃ i ∈ s, D i) ∧
    L.RealizesProfile W (.full I) (rise 0 T (⋃ i ∈ s, D i)) z := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    refine ⟨IsBand.empty, .of_nonpos ht hz (IsBand.empty.window_rise 0 T).toRadial ?_⟩
    intro r _
    rw [rise_of_notMem _ _ (Set.notMem_empty r)]
  | @insert j s hj ih =>
    obtain ⟨hd,hh⟩ := ih (fun i hi => hD i (Finset.mem_insert_of_mem hi))
      (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hj' := hD j (Finset.mem_insert_self _ _)
    have hv := (h j (Finset.mem_insert_self _ _)).sup hh
      (hj'.window_rise 0 T).toRadial (hd.window_rise 0 T).toRadial
    rw [Finset.set_biUnion_insert]
    refine ⟨hj'.union hd, ?_⟩
    refine hv.mono ((hj'.window_rise 0 T).toRadial.sup (hd.window_rise 0 T).toRadial)
      ((hj'.union hd).window_rise 0 T).toRadial ?_
    intro r _
    simp only [rise, Set.mem_union]
    split_ifs <;> simp_all only [le_max_left, le_max_right, max_self, le_refl]; tauto


/-- A finite-alphabet noise term in the place ideal is free at the new
frequencies. Only the tap at the floor is needed. -/
theorem noise_of_floor (he : v.e = 1) (hs : IsBand S)
    (hT : ∀ r ∈ S, r * T ≤ κ * Real.log (v.resPrime.val : ℝ))
    (ht : W.Typed I x) (h0 : W.At 0 x) (z : X → 𝓞 K) (hz : ∀ a, z a ∈ v.asIdeal) :
    L.RealizesProfile W (.full I) (rise 0 T S) (fun i w => z (x i w)) := by
  let δ (a : X) (b : X) : 𝓞 K := if b = a then 1 else 0
  let y (a : X) : W.Val (fun _ => 𝓞 K) := fun i w => δ a (x i w)
  have hy (a : X) : L.RealizesProfile W (.full I) (rise 0 T S) (z a • y a) := by
    have hf : L.RealizesProfile W (.full I) (rise 0 0 S) (y a) :=
      .of_nonpos (ht.map fun _ => δ a) (h0.map fun _ => δ a)
        (hs.window_rise 0 0).toRadial (by intro r _; simp [rise])
    apply hf.smul_boost (hs.window_rise 0 0).toRadial (hs.window_rise 0 T).toRadial
    intro hn r hr hpos
    have hmem : r ∈ S := by
      by_contra h
      rw [rise_of_notMem _ _ h] at hpos
      exact lt_irrefl _ hpos
    rw [rise_of_mem _ _ hmem] at hpos ⊢
    rw [rise_of_mem _ _ hmem, max_self, zero_add]
    have hlt : 0 < T := by simpa using hpos
    rw [max_eq_right hlt.le, le_div_iff₀' hr]
    exact (hT r hmem).trans (mul_le_mul_of_nonneg_left (split_log_lower he (hz a) hn) L.nonneg)
  refine (ScaledModel.RealizesProfile.sum (s := Finset.univ) (x := fun a => z a • y a)
    (fun a _ => hy a)).congr ?_
  exact .of_forall fun i => funext fun w => by
    simp [Finset.sum_apply, y, δ, smul_eq_mul, mul_ite]


omit [L.WindowLaws] in
lemma card_split (hf : v.f = 1) : Nat.card (𝓞 K ⧸ v.asIdeal) = v.resPrime.val := by
  change Submodule.cardQuot v.asIdeal = _
  rw [← Ideal.absNorm_apply, v.absNorm_eq, hf, pow_one]

omit [L.WindowLaws] in
private lemma residue_av (L : ScaledModel v κ) (i : L.I) (a : 𝓞 K) :
    (L.lab i).av (L.emb (a : K)) < 1 ↔ Ideal.Quotient.mk v.asIdeal a = 0 := by
  rw [L.av_emb, ← Real.one_rpow (L.t i),
    Real.rpow_lt_rpow_iff (v.abv.nonneg _) zero_le_one (L.t_pos i),
    v.abv_lt_one_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- At a split place the actual residue alphabet gives valid labels
for the single-period saturation rule. -/
theorem period_residue (hf : v.f = 1) (hs : IsBand S)
    (hc : Covers (v.resPrime.val : ℝ) S)
    {d : W.Val (fun _ => 𝓞 K ⧸ v.asIdeal)}
    (hw : L.RealizesProfile W (.full I) (rise 0 T S)
      (fun i w => Quotient.out (d i w))) : W.At (up T) d := by
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let : Finite (𝓞 K ⧸ v.asIdeal) :=
    Nat.finite_of_card_ne_zero ((card_split hf).trans_ne v.resPrime.property.ne_zero)
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hc' : Fintype.card (𝓞 K ⧸ v.asIdeal) = v.resPrime.val := by
    rw [← Nat.card_eq_fintype_card, card_split hf]
  refine L.at_of_win hs ⟨1,one_pos,(pow_one _).symm⟩ hc
    (fun _ a => L.emb ((Quotient.out a : 𝓞 K) : K)) (.of_forall fun i => ⟨?_,?_,?_⟩)
    (I := I) ?_
  · intro a
    exact (L.lab i).mem_O_of_isIntegral
      (IsIntegral.map L.emb.toIntAlgHom (Quotient.out a).property)
  · intro a
    have h := (residue_av L i (Quotient.out a ^ v.resPrime.val - Quotient.out a)).mpr
      (by rw [map_sub,map_pow, Ideal.Quotient.mk_out, ← hc', FiniteField.pow_card, sub_self])
    simpa using h
  · intro a b hab
    have hle : (L.lab i).av (L.emb ((Quotient.out a - Quotient.out b : 𝓞 K) : K)) ≤ 1 := by
      rw [L.av_emb]
      exact Real.rpow_le_one (v.abv.nonneg _) (v.abv_le_one _) (L.t_pos _).le
    have hn := (residue_av L i (Quotient.out a - Quotient.out b)).not.mpr
      (by rw [map_sub, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out]; exact sub_ne_zero.mpr hab)
    simpa using le_antisymm hle (not_lt.mp hn)
  · have hh := hw.has
    rw [L.view_full] at hh
    simpa only [ScaledModel.red_emb] using! hh

/-- At a split place the original windows imply the full tap on the
residue of each letter, with no additional positive-depth input. -/
theorem decode_split (he : v.e = 1) (hf : v.f = 1)
    (hs : IsBand S) (hc : Covers (v.resPrime.val : ℝ) S)
    (hT : ∀ r ∈ S, r * T ≤ κ * Real.log (v.resPrime.val : ℝ))
    (ht : W.Typed I x) (h0 : W.At 0 x) (z : X → 𝓞 K)
    (hw : L.RealizesProfile W (.full I) (rise 0 T S) (fun i w => z (x i w))) :
    W.At (up T) (fun i w => Ideal.Quotient.mk v.asIdeal (z (x i w)) :
      W.Val (fun _ => 𝓞 K ⧸ v.asIdeal)) := by
  let d (a : X) := Ideal.Quotient.mk v.asIdeal (z a)
  have hn := noise_of_floor he hs hT ht h0 (fun a => z a - Quotient.out (d a)) (by
    intro a
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, Ideal.Quotient.mk_out]
    exact sub_self _)
  apply period_residue (I := I) hf hs hc
  refine (hw.sub hn).congr (.of_forall fun i => funext fun w => ?_)
  exact sub_sub_cancel _ _



/-- Simultaneous recovery on all automorphisms of a leaf, including
the empty list of automorphisms. A single tap supplies the entire
digit, even when its components use different period covers. -/
theorem period_digit {J : Type} [Finite J] (g : J → 𝓞 K →+* 𝓞 K)
    (P : Ideal (𝓞 K)) [Finite (𝓞 K ⧸ P)] (hP : P = ⨅ j, v.asIdeal.comap (g j))
    (c : 𝓞 K) (hp : c ∈ P) (z : X → 𝓞 K) (d : X → (𝓞 K ⧸ P))
    (rep : (𝓞 K ⧸ P) → 𝓞 K) (hrep : ∀ a, Ideal.Quotient.mk P (rep a) = a)
    (he : v.e = 1) (hf : v.f = 1)
    {A : Type} (s : J → Finset A) (D : J → A → Set ℝ)
    (hs : ∀ j i, i ∈ s j → IsBand (D j i))
    (hc : ∀ j, Covers (v.resPrime.val : ℝ) (⋃ i ∈ s j, D j i))
    (hT : ∀ j i, i ∈ s j → ∀ r ∈ D j i, r * T ≤ κ * Real.log (v.resPrime.val : ℝ))
    (ht : W.Typed I x) (h0 : W.At 0 x)
    (hw : ∀ j i, i ∈ s j → L.RealizesProfile W (.full I) (rise 0 T (D j i))
      (fun a w => g j (c * z (x a w) + rep (d (x a w))))) :
    W.Has (Probe.tap (up T) : Probe L.series I _) (fun a w => d (x a w) :
      W.Val (fun _ => 𝓞 K ⧸ P)) := by
  let y (a : X) := c * z a + rep (d a)
  have hy (a : X) : Ideal.Quotient.mk P (y a) = d a := by
    simp [y, Ideal.Quotient.eq_zero_iff_mem.mpr hp,hrep]
  have hx (j : J) : W.At (up T)
      (fun a w => Ideal.Quotient.mk v.asIdeal (g j (y (x a w))) :
        W.Val (fun _ => 𝓞 K ⧸ v.asIdeal)) := by
    have hu := period_union (s j) (D j) (hs j) (ht.map fun _ b => g j (y b))
      (h0.map fun _ b => g j (y b)) (hw j)
    exact decode_split he hf hu.1 (hc j) (by
      intro r hr
      obtain ⟨i,hi,hr⟩ := Set.mem_iUnion₂.mp hr
      exact hT j i hi r hr) ht h0 (fun b => g j (y b)) hu.2
  have hall : W.At (up T) (fun a w j => Ideal.Quotient.mk v.asIdeal (g j (y (x a w))) :
      W.Val (fun _ => J → (𝓞 K ⧸ v.asIdeal))) := World.at_pi.mpr hx
  refine World.has_tap.mpr ⟨ht.map (fun _ => d), hall.of_factors (.of_forall ?_)⟩
  intro a w w' h
  rw [← hy, ← hy, Ideal.Quotient.eq, hP, Ideal.mem_iInf]
  intro j
  change g j (y (x a w) - y (x a w')) ∈ v.asIdeal
  rw [map_sub]
  exact Ideal.Quotient.eq.mp (congrFun h j)



omit [L.WindowLaws] in
lemma split_log_upper (c : 𝓞 K) (hdiv : c ∣ (v.resPrime.val : 𝓞 K)) :
    c ≠ 0 ∧ -Real.log (v.abv (c : K)) ≤ Real.log (v.resPrime.val : ℝ) := by
  obtain ⟨b,hb⟩ := hdiv
  have hp : (v.resPrime.val : K) = (c : K) * b := by exact_mod_cast hb
  have hc : c ≠ 0 := by
    intro h
    simp only [h, RingOfIntegers.coe_eq_algebraMap, map_zero, zero_mul] at hp
    exact (Nat.cast_ne_zero.mpr v.resPrime.property.ne_zero) hp
  have hl : (v.resPrime.val : ℝ)⁻¹ ≤ v.abv (c : K) := by
    rw [← v.abv_resPrime, hp, map_mul]
    exact mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one b)
  have ht := Real.log_le_log (inv_pos.mpr (by exact_mod_cast v.resPrime.property.pos)) hl
  rw [Real.log_inv] at ht
  exact ⟨hc,by linarith⟩

/-- After subtracting a digit we can restore any old window, including
an automorphism absent from the new markers. The loss is uniform over
old frequencies above M, and can exceed T for a small choice of M. -/
theorem restore_marker {M : ℝ} (hM : 0 < M) (hs : IsBand S)
    (hfreq : ∀ r ∈ S, M ≤ r) {z d : W.Val (fun _ => 𝓞 K)}
    {c : 𝓞 K} (hdiv : c ∣ (v.resPrime.val : 𝓞 K))
    (hd : W.Typed I d) (hd₀ : W.At 0 d) (hdT : W.At (up T) d)
    (hw : L.RealizesProfile W (.full I) (rise 0 T S) (c • z + d)) :
    L.RealizesProfile W (.full I)
      (rise 0 (T - κ * Real.log (v.resPrime.val : ℝ) / M) S) z := by
  have hrad := (hs.window_rise 0 T).toRadial
  have hv : L.RealizesProfile W (.full I) (rise 0 T S) d :=
    .of_at hd hd₀ hdT hrad (by intro r _; unfold rise; split <;> simp)
  have hh := hw.sub hv
  rw [add_sub_cancel_right] at hh
  obtain ⟨hc,hlog⟩ := split_log_upper c hdiv
  have hx := (ScaledModel.RealizesProfile.smul_iff hrad hc).mp hh
  refine hx.mono (hrad.tilt (L.val_glob hc).nonneg)
    (hs.window_rise 0 _).toRadial ?_
  intro r hr
  by_cases hm : r ∈ S
  · rw [rise_of_mem _ _ hm, rise_of_mem _ _ hm]
    apply max_le_max le_rfl
    refine sub_le_sub (le_max_right _ _) ?_
    have hlog0 : 0 ≤ Real.log (v.resPrime.val : ℝ) :=
      Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_lt.le)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog L.nonneg) hr.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg L.nonneg hlog0) hM (hfreq _ hm))
  rw [rise_of_notMem _ _ hm]
  exact le_max_left _ _


end Readings
end TwoBand.Calibration

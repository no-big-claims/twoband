import TwoBand.Calibration.DisconnectedBands
import TwoBand.Calibration.SplitRun
import TwoBand.Calibration.RunOrder

/-!
The finite form of the placement lemma with arithmetic data. Install
one split prime per run, use all its conjugates, and retain the actual
ordered list of steps. A mask records which runs are on a given leaf.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule
open Real NumberField Finset OAI.NumberTheory.Beal
open scoped Classical

variable {F K : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J : ℕ} {u v τ ξ C θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}

abbrev Allowed (K : Type) [Field K] [NumberField K] (bad : Finset ℕ) :=
  {q : SplitPrime K // q.v.resPrime.val ∉ bad}

def lp (K : Type) [Field K] [NumberField K] (bad : Finset ℕ) (q : Allowed K bad) := q.val.lp

/-- All data for every level. The run generators are independent of
the choice of candidate, symbol, and level. -/
structure Assembly (A : F → ℕ → Finset Band) (k L J : ℕ) (bad : Finset ℕ)
    (g : F → 𝓞 K ≃+* 𝓞 K) (σ : Fin e ≃ Gal(K/ℚ)) (θ δ u v τ ξ W G ε C₀ : ℝ) where
  Z : Construction A k e L J (lp K bad) θ δ u v τ ξ W G ε
  q : F × Fin k → Allowed K bad
  window : ∀ a, let d := runWidth (Z.P a.1).free e a.2.val
                d ≤ (q a).val.lp ∧ (q a).val.lp ≤ d + 2 * ε
  data : ∀ a, RunData (q a).val (g a.1) σ C₀

/-- No prescribed translation, residue, order, tiling, generator or
representative is an input. The two short-interval hypotheses supply
the split primes. The set of excluded primes may depend on the scales. -/
theorem common_fillers (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (A : F → ℕ → Finset Band) (hd : ∀ l i, i ≤ k → PatternInput.Apart (A l i))
    (h0 : ∀ l, A l 0 = ∅) :
    ∃ θ C δ C₀ : ℝ, 0 < θ ∧ θ < C ∧ 0 < δ ∧ 0 ≤ C₀ ∧
    ∀ {e L J : ℕ} {u v τ ξ W G ε : ℝ} (bad : Finset ℕ)
      (g : F → 𝓞 K ≃+* 𝓞 K) (σ : Fin e ≃ Gal(K/ℚ)),
      Scales k (slotsNeeded A k e L J) C u v τ ξ W G ε →
      Supply (lp K bad) k τ u v ξ →
      (∀ x : ℝ, u / 2 / e ≤ x → x ≤ W → ∃ q : Allowed K bad, x ≤ q.val.lp ∧ q.val.lp ≤ x + ξ) →
      Nonempty (Assembly A k L J bad g σ θ δ u v τ ξ W G ε C₀) := by
  obtain ⟨θ,C,δ,ht,hc,hδ,h⟩ := disconnected A hd h0
  obtain ⟨C₀,hc₀,hr⟩ := split_runs K
  refine ⟨θ,C,δ,C₀,ht,hc,hδ,hc₀,?_⟩
  intro e L J u v τ ξ W G ε bad g σ spec supply more
  have he : 0 < e := Nat.zero_lt_of_lt (σ.symm 1).isLt
  obtain ⟨Z⟩ := h (lp K bad) he spec supply
  obtain ⟨q,hq⟩ := Z.choose_runs more
  exact ⟨⟨Z,fun a => q a.1 a.2,fun a => hq a.1 a.2,
    fun a => Classical.choice (hr (q a.1 a.2).val (g a.1) σ)⟩⟩

namespace Assembly
variable (U : Assembly A k L J bad g σ θ δ u v τ ξ W G ε C₀)

def mult (mask : F → Prop) (i : RunKey F k e) :=
  if mask i.1.1 then (U.data i.1).c i.2 else 1

/-- Integer product in the actual descending order, allowing each
leaf to participate in a different subset of the runs. -/
theorem whole_product (s : Fin (k+1)) (mask : F → Prop) {xs : List (RunKey F k e)}
    (hn : xs.Nodup) (hx : xs.toFinset = runSet F k e s.val) :
    ∃ z : ℤ, ((U.Z.p (some s)).val.v.resPrime.val : 𝓞 K) * (xs.map (U.mult mask)).prod =
      (z : 𝓞 K) := by
  choose z _ hz using fun a => (U.data a).product
  let T := (univ : Finset F) ×ˢ (univ.filter fun i : Fin k => s.val ≤ i.val)
  refine ⟨((U.Z.p (some s)).val.v.resPrime.val : ℤ) *
    ∏ a ∈ T, (if mask a.1 then z a else 1),?_⟩
  rw [← List.prod_toFinset _ hn,hx,runSet,prod_product,Int.cast_mul,Int.cast_natCast,Int.cast_prod]
  congr 1
  refine prod_congr rfl fun a _ => ?_
  by_cases ha : mask a.1
  · simpa only [mult,ite_eq_left ha] using hz a
  · simp [mult,ha]

/-- Every symbol gets a bounded list in strict decreasing frequency
order followed by a single completion. The list is independent of j. -/
theorem ordered_level (l : Fin L) (s : Fin (k+1)) :
    ∃ xs : List (RunKey F k e), xs.Nodup ∧ xs.toFinset = runSet F k e s.val ∧
      xs.length = Fintype.card F * (k-s.val) * e ∧
      xs.Pairwise (fun i j => U.Z.placed.rank l j < U.Z.placed.rank l i) ∧
      ∀ mask, ∃ z : ℤ, ((U.Z.p (some s)).val.v.resPrime.val : 𝓞 K) *
        (xs.map (U.mult mask)).prod = (z : 𝓞 K) := by
  obtain ⟨xs,hn,hx,hc,ho⟩ := U.Z.placed.run_order l s.val
  exact ⟨xs,hn,hx,hc,ho,fun mask => U.whole_product s mask hn hx⟩

end Assembly
end TwoBand.Calibration.Period.Schedule

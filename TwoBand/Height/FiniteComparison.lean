import TwoBand.Height.SymPower

/-!
# Descending finite transfers to a height comparison

The set of places need not be finite. It can change under extensions,
and each approximant may use a different degree and different test
indices. Matching local masses is needed only over nonzero net terms.
This lemma isolates the final step of the spectral comparison. It
requires the existence of matching transfers with small errors.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Height
open scoped BigOperators Classical

section Descent
variable {S : Type*} {V : Type*} [Fintype V]

/-- Pull a sum back along a finite collection of places, even when many
extensions lie over the same base place. The degree hypothesis implies
that all nonzero terms of the base sum lie in the finite image. -/
theorem sum_over_places (π : V → S) (weight net : S → ℝ) (w : V → ℝ)
    (degrees : ∀ s, net s ≠ 0 → (∑ i, if π i = s then w i else 0) = weight s) :
    (∑ᶠ s, weight s * net s) = ∑ i, w i * net (π i) := by
  have hf (s : S) : weight s * net s =
      ∑ i, if π i = s then w i * net (π i) else 0 := by
    by_cases hz : net s = 0
    · rw [hz, mul_zero, eq_comm]
      apply Finset.sum_eq_zero
      intro i _
      split <;> simp_all only [mul_zero]
    rw [← degrees s hz, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all only [zero_mul]
  have hs : Function.support (fun s => weight s * net s) ⊆ ↑(Finset.univ.image π) := by
    intro s h
    by_contra hv
    apply h
    change weight s * net s = 0
    rw [hf]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : π i ≠ s := fun heq => hv (Finset.mem_image.mpr ⟨i,hi,heq⟩)
    simp [hne]
  rw [finsum_eq_sum_of_support_subset _ hs]
  simp_rw [hf]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_image_of_mem π hi, ↓reduceIte]

end Descent

section Comparison
variable {S : Type*} {V P H : Type} [Fintype V] [Fintype P] [Fintype H] {n e : ℕ}

/-- The data needed to compare a particular arithmetic instance to a
finite symmetric transfer. There is no restriction on the base field,
local gain formula, mark profile or archimedean correction. -/
structure Compares (weight net : S → ℝ) (mark corr : ℝ)
    (D : SymTransferData n e V P H) (π : V → S) : Prop where
  positive : ∀ i, 0 ≤ D.n_v i
  degrees : ∀ s, net s ≠ 0 → (∑ i, if π i = s then D.n_v i else 0) = weight s
  local_le : ∀ i, net (π i) ≤ D.G_v i - D.w_v i * D.h_alpha i
  mark_le : D.markHeightInt ≤ mark
  corr_le : D.C_P_val + D.D_P_val ≤ corr

variable {weight net : S → ℝ} {mark corr : ℝ} {D : SymTransferData n e V P H} {π : V → S}

theorem Compares.net_le (h : Compares weight net mark corr D π) :
    (∑ᶠ s, weight s * net s) ≤ ∑ i, D.n_v i * (D.G_v i - D.w_v i * D.h_alpha i) := by
  rw [sum_over_places π weight net D.n_v h.degrees]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h.local_le i) (h.positive i))

theorem Compares.finite_bound (h : Compares weight net mark corr D π)
    {u v : ℝ} (hu : |D.W_Q_t| ≤ u)
    (hv : D.totalErr / ((e : ℝ) * (dynkinIndex n : ℝ)) ≤ v) :
    (∑ᶠ s, weight s * net s) ≤ mark + corr / 2 + 6*u + v := by
  linarith only [h.net_le, h.mark_le, h.corr_le,
    D.prop_E2transfer_of_small_errors hu hv]

/-- The limiting comparison, conditional on arithmetic realizations. No
common indexing set, uniform rate or choice of a sequence is required. -/
theorem height_bound_of_transfers (weight net : S → ℝ) (mark corr : ℝ)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (n e : ℕ) (V P H : Type) (_ : Fintype V) (_ : Fintype P) (_ : Fintype H)
        (D : SymTransferData n e V P H) (π : V → S),
        Compares weight net mark corr D π ∧ |D.W_Q_t| ≤ ε ∧
        D.totalErr / ((e : ℝ) * (dynkinIndex n : ℝ)) ≤ ε) :
    (∑ᶠ s, weight s * net s) ≤ mark + corr / 2 := by
  by_contra! hgap
  let δ := ((∑ᶠ s, weight s * net s) - (mark + corr / 2)) / 8
  obtain ⟨n,e,V,P,H,iV,iP,iH,D,π,hm,hu,hv⟩ := h δ (div_pos (sub_pos.mpr hgap) (by norm_num))
  have hh := hm.finite_bound hu hv
  unfold δ at hh
  linarith

end Comparison
end TwoBand.Height

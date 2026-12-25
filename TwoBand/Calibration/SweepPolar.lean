import TwoBand.Calibration.PeriodCompletion

/-!
Selection and matching for the two flags in §7.5–7.6.
The matching proof uses the first time a pivot appears in V + F_j.
It needs no choices of elimination order and works over an arbitrary
field, including the residue fields.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration
open Module
open scoped Classical BigOperators

/-- Finite form of the selection lemma C5. The loss of the basal
extension is charged once, even for an arbitrary set of candidates. -/
theorem select_level {X J : Type*} (G : ℕ) (extend : ℕ → X → J → X → Prop)
    (base : ℕ → X → J → X) (D : ℕ → X → ℝ) (x₀ : X)
    (valid : ℕ → X → Prop) (h0 : valid 0 x₀)
    (hv : ∀ i < G, ∀ x, valid i x → ∀ j y, extend i x j y → valid (i+1) y)
    {ε δ : ℝ} (hcap : ∀ x, valid G x → D G x < D 0 x₀ + G * ε)
    (hb : ∀ i < G, ∀ x, valid i x → ∀ j, D i x - δ ≤ D (i+1) (base i x j)) :
    ∃ i < G, ∃ x, valid i x ∧ ∀ j y, extend i x j y →
      D (i+1) y ≤ D (i+1) (base i x j) + ε + δ := by
  by_contra! h
  have grow (i : ℕ) (hi : i ≤ G) :
      ∃ x, valid i x ∧ D 0 x₀ + i * ε ≤ D i x := by
    induction i with
    | zero => exact ⟨x₀, h0, by simp⟩
    | succ i ih =>
      have hi' : i < G := hi
      obtain ⟨x, hx, hg⟩ := ih hi'.le
      obtain ⟨j, y, he, hd⟩ := h i hi' x hx
      refine ⟨y, hv i hi' x hx j y he, ?_⟩
      rw [Nat.cast_succ]
      linarith [hb i hi' x hx j]
  obtain ⟨x, hx, hx'⟩ := grow G le_rfl
  exact (hcap x hx).not_ge hx'

section Match
variable {K : Type} [Field K] {n : ℕ}

/-- An available row with specified first nonzero coordinate. -/
def Starts (U : Submodule K (Fin n → K)) (i : Fin n) : Prop :=
  ∃ x ∈ U, (∀ j < i, x j = 0) ∧ x i ≠ 0

def suffixSpace (K : Type) [Field K] (n k : ℕ) : Submodule K (Fin n → K) where
  carrier := {x | ∀ j : Fin n, j.val < k → x j = 0}
  add_mem' {x y} hx hy j hj := by simp [hx j hj, hy j hj]
  zero_mem' _ _ := rfl
  smul_mem' c {x} hx j hj := by simp [hx j hj]

private lemma row_rank (A B : Submodule K (Fin n → K)) (i : Fin n)
    (hB : ∀ x, x ∈ B ↔ x ∈ A ∧ x i = 0) :
    (finrank K A : ℝ) - finrank K B =
      if ∃ x ∈ A, x i ≠ 0 then (1 : ℝ) else 0 := by
  have hle : B ≤ A := fun x hx => ((hB x).mp hx).1
  split
  · next hx =>
    obtain ⟨x,hx,hi⟩ := hx
    have hlt : B < A := lt_of_le_not_ge hle fun hh => hi ((hB x).mp (hh hx)).2
    let f : A →ₗ[K] K := (LinearMap.proj (R := K) (φ := fun _ : Fin n => K) i).comp A.subtype
    have hker : LinearMap.ker f = B.comap A.subtype := by
      ext ⟨z,hz⟩
      change z i = 0 ↔ z ∈ B
      simp only [hB, hz, true_and]
    have hk : finrank K (LinearMap.ker f) = finrank K B := by
      rw [hker]
      exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)
    have hr : finrank K (LinearMap.range f) ≤ 1 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_self K)
    have he := LinearMap.finrank_range_add_finrank_ker f
    have hd := Submodule.finrank_lt_finrank_of_lt hlt
    rw [show finrank K A = finrank K B + 1 by omega, Nat.cast_add, Nat.cast_one]
    ring
  · next hx =>
    have he : A = B := le_antisymm (fun x ha => (hB x).mpr
      ⟨ha, Classical.byContradiction fun hh => hx ⟨x,ha,hh⟩⟩) hle
    rw [he, sub_self]

private lemma starts_count (U : Submodule K (Fin n → K)) :
    (∑ i, if Starts U i then (1 : ℝ) else 0) = finrank K U := by
  let R (k : ℕ) := (finrank K (U ⊓ suffixSpace K n k : Submodule K (Fin n → K)) : ℝ)
  have he (i : Fin n) :
      (if Starts U i then (1 : ℝ) else 0) = R i.val - R (i.val+1) := by
    let A := U ⊓ suffixSpace K n i.val
    let B := U ⊓ suffixSpace K n (i.val + 1)
    have hc (x : Fin n → K) : x ∈ B ↔ x ∈ A ∧ x i = 0 := by
      refine ⟨fun h => ⟨⟨h.1, fun j hj => h.2 j (by omega)⟩, h.2 i (by omega)⟩, ?_⟩
      rintro ⟨⟨hu,ha⟩,hi⟩
      refine ⟨hu, fun j hj => ?_⟩
      by_cases hj' : j = i
      · exact hj' ▸ hi
      · exact ha j (by omega)
    have hx : Starts U i ↔ ∃ x ∈ A, x i ≠ 0 := by
      exact ⟨fun ⟨x,hx,hz,hi⟩ => ⟨x,⟨hx,hz⟩,hi⟩,
        fun ⟨x,hx,hi⟩ => ⟨x,hx.1,hx.2,hi⟩⟩
    simp only [hx]
    exact (row_rank A B i hc).symm
  have hz : suffixSpace K n 0 = ⊤ := by
    exact top_unique fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)
  have hn : suffixSpace K n n = ⊥ := by
    apply bot_unique
    intro x hx
    rw [Submodule.mem_bot]
    exact funext fun j => hx j j.isLt
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun j => R j - R (j+1)), Finset.sum_range_sub']
  dsimp only [R]
  rw [hz, hn, inf_top_eq, inf_bot_eq, finrank_bot, Nat.cast_zero, sub_zero]

private lemma prefix_rank (K : Type) [Field K] {n : ℕ} (i : Fin n) :
    (finrank K (prefixSpace K n (i.val+1)) : ℝ) - finrank K (prefixSpace K n i.val) = 1 := by
  have hc (x : Fin n → K) : x ∈ prefixSpace K n i.val ↔
      x ∈ prefixSpace K n (i.val+1) ∧ x i = 0 := by
    refine ⟨fun h => ⟨fun j hj => h j (by omega), h i le_rfl⟩, ?_⟩
    rintro ⟨ha,hi⟩ j hj
    by_cases hj' : j = i
    · exact hj' ▸ hi
    · exact ha j (by omega)
  rw [row_rank _ _ i hc]
  apply ite_eq_left
  exact ⟨Pi.single i 1, fun j hj => Pi.single_eq_of_ne (by omega) _,
    by simp⟩


/-- The rank jump is the last-coordinate pivot multiplicity of V. -/
def lastPivot (V : Submodule K (Fin n → K)) (j : Fin n) : ℕ :=
  finrank K (V ⊓ prefixSpace K n (j.val+1) : Submodule K (Fin n → K)) -
    finrank K (V ⊓ prefixSpace K n j.val : Submodule K (Fin n → K))

lemma lastPivot_eq (V : Submodule K (Fin n → K)) (j : Fin n) :
    (lastPivot V j : ℝ) = if ∃ v ∈ V, (∀ l > j, v l = 0) ∧ v j ≠ 0 then 1 else 0 := by
  let A := V ⊓ prefixSpace K n (j.val+1)
  let B := V ⊓ prefixSpace K n j.val
  have hc (x : Fin n → K) : x ∈ B ↔ x ∈ A ∧ x j = 0 := by
    refine ⟨fun h => ⟨⟨h.1, fun l hl => h.2 l (by omega)⟩, h.2 j le_rfl⟩, ?_⟩
    rintro ⟨ha,hj⟩
    refine ⟨ha.1, fun l hl => ?_⟩
    by_cases h : l = j
    · exact h ▸ hj
    · exact ha.2 l (by omega)
  have he : (∃ x ∈ A, x j ≠ 0) ↔ ∃ v ∈ V, (∀ l > j, v l = 0) ∧ v j ≠ 0 :=
    ⟨fun ⟨x,hx,hj⟩ => ⟨x,hx.1,hx.2,hj⟩, fun ⟨x,hx,h,hj⟩ => ⟨x,⟨hx,h⟩,hj⟩⟩
  rw [lastPivot, Nat.cast_sub (finrank_inf_prefixSpace_mono V (Nat.le_succ j.val)),
      row_rank A B j hc, he]

def stage (V : Submodule K (Fin n → K)) (j : ℕ) := V ⊔ prefixSpace K n j

private lemma stage_jump (V : Submodule K (Fin n → K)) (j : Fin n) :
    (finrank K (stage V (j.val+1)) : ℝ) - finrank K (stage V j.val) = 1 - lastPivot V j := by
  have hr (m : ℕ) :
      (finrank K (stage V m) : ℝ) + finrank K (V ⊓ prefixSpace K n m : Submodule K (Fin n → K)) =
        (finrank K V : ℝ) + finrank K (prefixSpace K n m) := by
    exact_mod_cast V.finrank_sup_add_finrank_inf_eq (prefixSpace K n m)
  rw [lastPivot, Nat.cast_sub (finrank_inf_prefixSpace_mono V (Nat.le_succ j.val))]
  linarith [hr j.val, hr (j.val+1), prefix_rank K j]

private lemma exists_stage (V : Submodule K (Fin n → K)) (i : Fin n) :
    Starts (stage V (i.val+1)) i := by
  refine ⟨Pi.single i 1, Submodule.mem_sup_right ?_, ?_, by simp⟩
  · intro j hj
    exact Pi.single_eq_of_ne (by omega) _
  · intro j hj
    exact Pi.single_eq_of_ne hj.ne _

/-- Count the newly available rows at every insertion, then integrate
any cost vanishing at the initial stage. -/
private lemma stage_charge (V : Submodule K (Fin n → K)) (cost : ℕ → ℝ)
    (hz : cost 0 = 0) (k : Fin n → ℕ)
    (hk : ∀ i j, Starts (stage V j) i ↔ k i ≤ j) :
    ∑ i, cost (k i) = ∑ j : Fin n, cost (j.val+1) * (1 - lastPivot V j) := by
  let F (j : ℕ) := ∑ i, if k i ≤ j then cost (k i) else 0
  let B (j : ℕ) (i : Fin n) : ℝ := if k i ≤ j then 1 else 0
  have hB (j : ℕ) : ∑ i, B j i = (finrank K (stage V j) : ℝ) := by
    rw [← starts_count]
    simp only [hk, B]
  have hdiff (j : Fin n) :
      cost (j.val+1) * (1 - lastPivot V j) = F (j.val+1) - F j.val := by
    rw [← stage_jump, ← hB, ← hB, ← Finset.sum_sub_distrib, Finset.mul_sum]
    unfold F B
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : k i ≤ j.val
    · simp [h, show k i ≤ j.val + 1 by omega]
    by_cases h' : k i ≤ j.val + 1
    · simp [show k i = j.val + 1 by omega]
    · simp [h, h']
  have hF0 : F 0 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    split
    · next h => rw [show k i = 0 by omega, hz]
    · rfl
  have hFn : F n = ∑ i, cost (k i) := by
    refine Finset.sum_congr rfl fun i _ => ite_eq_left ?_
    exact ((hk i _).mp (exists_stage V i)).trans i.isLt
  simp_rw [hdiff]
  rw [Fin.sum_univ_eq_sum_range (fun j => F (j+1) - F j), Finset.sum_range_sub, hF0, hFn, sub_zero]

/-- A row for each different first index gives an actual basis. -/
private lemma triangular_basis (v : Fin n → Fin n → K)
    (hz : ∀ i, ∀ j < i, v i j = 0) (hn : ∀ i, v i i ≠ 0) :
    ∃ B : Basis (Fin n) K (Fin n → K), ⇑B = v := by
  have hind : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c h i
    by_contra hi
    let s := Finset.univ.filter fun j => c j ≠ 0
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image s id
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have hh := congrFun h m
    rw [Finset.sum_apply, Finset.sum_eq_single m] at hh
    · exact (mul_ne_zero (Finset.mem_filter.mp hm).2 (hn m)) hh
    · intro j _ hj
      by_cases hc : c j = 0
      · simp [hc]
      have hle : m ≤ j := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)
      simp [hz j m (lt_of_le_of_ne hle (Ne.symm hj))]
    · simp
  have hcard : Fintype.card (Fin n) = finrank K (Fin n → K) := (finrank_pi K).symm
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' v hind hcard,
    coe_basisOfLinearIndependentOfCardEqFinrank' v hind hcard⟩


/-- Availability among the coordinates with weights at least u. -/
def available (K : Type) [Field K] (h : Fin n → ℝ) (u : ℝ) :
    Submodule K (Fin n → K) where
  carrier := {x | ∀ i, h i < u → x i = 0}
  add_mem' {x y} hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' c {x} hx i hi := by simp [hx i hi]

/-- Lemma C6-depths, including the basis and the exact sum of gains.
Weakly decreasing depths and endpoint depths are allowed. -/
theorem matching_depths (V : Submodule K (Fin n → K)) (h : Fin n → ℝ) (H : ℝ)
    (hseq : Antitone h) (hlo : ∀ i, 0 ≤ h i) (hhi : ∀ i, h i ≤ H) :
    ∃ (B : Basis (Fin n) K (Fin n → K)) (w : Fin n → ℝ),
      (∀ i, B i i ≠ 0 ∧ (∀ j < i, B i j = 0) ∧ h i ≤ w i ∧ w i ≤ H ∧
        B i ∈ V ⊔ available K h (w i) ∧
        B i ∈ available K (fun j => H - h j) (H - h i) ∧
        (w i - h i) / 2 ∈ Set.Icc (0 : ℝ) (H / 2)) ∧
      ∑ i, (w i - h i) / 2 = (∑ j, (lastPivot V j : ℝ) * (H - h j)) / 2 := by
  have hex (i : Fin n) : ∃ j, Starts (stage V j) i := ⟨_, exists_stage V i⟩
  let k := fun i => Nat.find (hex i)
  have hk (i : Fin n) (j : ℕ) : Starts (stage V j) i ↔ k i ≤ j := by
    refine ⟨fun h => Nat.find_min' (hex i) h, fun h => ?_⟩
    obtain ⟨v,hv,hz,hne⟩ := Nat.find_spec (hex i)
    exact ⟨v, (sup_le_sup_left (prefixSpace_monotone n h) V) hv, hz, hne⟩
  have hki (i : Fin n) : k i ≤ i.val+1 := (hk i _).mp (exists_stage V i)
  have hrow (i : Fin n) := (hk i (k i)).mpr le_rfl
  unfold Starts at hrow
  choose v hv hz hne using hrow
  obtain ⟨B,hB⟩ := triangular_basis v hz hne
  let c : ℕ → ℝ := fun m => if hm : 0 < m ∧ m ≤ n then H - h ⟨m-1, by omega⟩ else 0
  have hc (j : Fin n) : c (j.val+1) = H - h j := by
    simp [c, j.isLt]
  let w := fun i => H - c (k i)
  have hfirst (i : Fin n) : h i ≤ w i ∧ w i ≤ H ∧ v i ∈ V ⊔ available K h (w i) := by
    have hbound := hki i
    by_cases h0 : k i = 0
    · have hwi : w i = H := by simp [w,h0,c]
      rw [hwi]
      have hvi := hv i
      rw [h0, stage, prefixSpace_zero, sup_bot_eq] at hvi
      exact ⟨hhi i, le_rfl, Submodule.mem_sup_left hvi⟩
    let j : Fin n := ⟨k i - 1, by omega⟩
    have hj : k i = j.val + 1 := by dsimp [j]; omega
    have hwi : w i = h j := by rw [show w i = H - c (k i) from rfl, hj, hc]; ring
    rw [hwi]
    refine ⟨hseq (show j ≤ i by dsimp [j]; omega), hhi j, ?_⟩
    have hsub : prefixSpace K n (k i) ≤ available K h (h j) := by
      intro x hx l hl
      have hlt : j < l := lt_of_not_ge (fun hlj => hl.not_ge (hseq hlj))
      exact hx l (by omega)
    exact (sup_le_sup_left hsub V) (hv i)
  refine ⟨B,w,?_,?_⟩
  · intro i
    rw [hB]
    obtain ⟨hl,hu,ha⟩ := hfirst i
    refine ⟨hne i, hz i, hl, hu, ha, ?_, by constructor <;> linarith [hlo i]⟩
    intro j hj
    exact hz i j (lt_of_not_ge (fun hij => hj.not_ge (sub_le_sub_left (hseq hij) H)))
  · have hs := stage_charge V c (by simp [c]) k hk
    simp_rw [hc, mul_sub, mul_one] at hs
    rw [Finset.sum_sub_distrib] at hs
    have hw (i : Fin n) : w i - h i = (H - h i) - c (k i) := by unfold w; ring
    rw [← Finset.sum_div]
    simp_rw [hw]
    rw [Finset.sum_sub_distrib, hs, sub_sub_cancel]
    simp_rw [mul_comm (lastPivot V _ : ℝ)]

end Match
end TwoBand.Calibration

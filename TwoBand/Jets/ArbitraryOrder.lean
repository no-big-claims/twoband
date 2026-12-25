import OAI.NumberTheory.Beal.JetBounds.Aligned

/-!
# M1.1 · Arbitrary-Order Multi-Slot Jets (`spectral-main.tex` §6)

Lifts `OAI.NumberTheory.Beal.Jets.Frame` (`block`, `jet`, `joint`, `cap_joint`,
`cap_star_joint`) from order `j ≤ 2` to arbitrary integer orders `2 * j ≤ b.n` and
arbitrary per-slot order profiles `q : α → ℕ`, including:
* `common_teich_weighted` — weighted simultaneous Teichmüller clearing modulo
  `∏ i ∈ s, P.eta (f i) ^ q i` with exact charge `∑ i ∈ s, q i * P.w (f i) c`;
* `bezout_weighted` — arbitrary-order weighted Bézout certificate at shift `s`;
* `cap_jet'` and `cap_layered` — exact capacities for arbitrary order `j`
  and antitone multi-layer profiles `f : ℕ → Strip b` at a single slot;
* `cap_jointMixed` and `cap_star_jointMixed` — exact joint capacity for
  distinct slots `σ i` carrying arbitrary orders `q i : ℕ` (including zeros!)
  with weighted pair contacts `∑_{k < i} q i * q k * P.w (σ i) (P.eta (σ k))`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Jets

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField Filter
open scoped Classical

section PrismWeighted

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] (P : Prism p E)

/-- Weighted Teichmüller clearing modulo `∏ i ∈ s, P.eta (f i) ^ q i`. -/
theorem common_teich_weighted {ι : Type*} (s : Finset ι) (f : ι → Slot p E)
    (q : ι → ℕ) (c : P.R) (h : ∀ i ∈ s, P.ev (f i) c ≠ 0) :
    ∃ z b : P.R, P.isTeich z ∧ z ≠ 0 ∧
      (∀ j, P.w j z = ∑ i ∈ s, (q i : ℝ) * P.w (f i) c) ∧
      (∏ i ∈ s, P.eta (f i) ^ q i) ∣ z - c * b := by
  let t (i : ι) := P.teich (f i).1 (P.ev (f i) c)
  have tt i : P.isTeich (t i) := P.isTeich_teich ..
  have et i : P.ev (f i) (t i) = P.ev (f i) c :=
    P.ev_teich _ (f i).2 _ (P.norm_ev_le_one ..)
  have nt j i (hi : i ∈ s) : P.ev j (t i) ≠ 0 := by
    apply P.teich_ne (tt i)
    intro h0
    exact h i hi ((et i).symm.trans (by rw [h0, map_zero]))
  obtain ⟨b, hb⟩ : c ∣ (∏ i ∈ s, t i ^ q i) - (∏ i ∈ s, (t i - c) ^ q i) := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd]
    simp [map_prod, map_pow]
  refine ⟨∏ i ∈ s, t i ^ q i, b,
    P.teich_prod s (fun i => t i ^ q i) (fun i _ => P.teich_pow (tt i) (q i)), ?_, ?_, ?_⟩
  · intro h0
    let i₀ : Slot p E := (0, Classical.ofNonempty)
    have := congrArg (P.ev i₀) h0
    rw [map_prod, map_zero] at this
    refine (Finset.prod_ne_zero_iff.mpr fun i hi => ?_) this
    rw [map_pow]
    exact pow_ne_zero _ (nt i₀ i hi)
  · intro j
    rw [P.w_prod s (fun i => t i ^ q i) j
      (fun i hi => by rw [map_pow]; exact pow_ne_zero _ (nt j i hi))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [P.w_pow, P.teich_w (tt i) j (f i)]
    simp [Prism.w, et]
  · rw [← hb, sub_sub_cancel]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow_of_dvd ?_ (q i)
    rw [← P.ker, map_sub, et, sub_self]

/-- Weighted Bézout certificate at shift `s` with arbitrary per-embedding exponents `q`
(supported on positive-order embeddings). -/
theorem bezout_weighted (s : ℕ) (S : Finset (E →+* ℂ_[p]))
    (q : (E →+* ℂ_[p]) → ℕ) (hq : ∀ σ ∈ S, 1 ≤ q σ) (c : P.R)
    (hc : ∀ σ ∈ S, P.ev (s, σ) c ≠ 0) :
    ∃ z b : P.R, P.isTeich z ∧ z ≠ 0 ∧
      (∏ σ ∈ S, P.eta (s, σ) ^ q σ) ∣
        z - ∑ σ ∈ S, (∏ τ ∈ S.erase σ, P.eta (s, τ) ^ q τ) * c * b := by
  classical
  let co (σ : E →+* ℂ_[p]) : P.R := ∏ τ ∈ S.erase σ, P.eta (s, τ) ^ q τ
  let x : P.R := ∑ σ ∈ S, co σ * c
  have hco_self (σ) : P.ev (s, σ) (co σ) ≠ 0 := by
    unfold co
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro τ hτ
    rw [map_pow]
    exact pow_ne_zero _ (P.ev_eta_ne fun h => (Finset.mem_erase.mp hτ).1 (congrArg Prod.snd h).symm)
  have hx (σ) (hσ : σ ∈ S) : P.ev (s, σ) x ≠ 0 := by
    unfold x
    rw [map_sum, Finset.sum_eq_single_of_mem σ hσ]
    · rw [map_mul]; exact mul_ne_zero (hco_self σ) (hc σ hσ)
    · intro τ hτ hne
      rw [map_mul]
      have hd : P.eta (s, σ) ∣ co τ :=
        (dvd_pow_self _ (by have := hq σ hσ; omega)).trans
          (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne.symm, hσ⟩))
      have hz : P.ev (s, σ) (co τ) = 0 := (P.ker ..).mpr hd
      rw [hz, zero_mul]
  obtain ⟨z, b, hz, hnz, _, hd⟩ :=
    common_teich_weighted P S (fun σ => (s, σ)) q x hx
  refine ⟨z, b, hz, hnz, ?_⟩
  rw [← Finset.sum_mul]
  exact hd

/-- Weighted scalar charge across a slot set `S` with order profile `q`. -/
def wCharge {α : Type*} (q : α → ℕ) (S : Finset α) (σ : α → Slot p E) (a : P.R) : ℝ :=
  ∑ i ∈ S, (q i : ℝ) * P.w (σ i) a

theorem wCharge_nonneg {α : Type*} (q : α → ℕ) (S : Finset α) (σ : α → Slot p E) (a : P.R) :
    0 ≤ wCharge P q S σ a :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (P.w_nonneg ..)

theorem wCharge_filter_pos {α : Type*} [DecidableEq α] (q : α → ℕ) (S : Finset α)
    (σ : α → Slot p E) (a : P.R) :
    wCharge P q (S.filter (fun i => 0 < q i)) σ a = wCharge P q S σ a := by
  unfold wCharge
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · have : q i = 0 := by omega
    simp [this]

/-- Weighted pairwise slot contacts `∑_{k < i} q i * q k * P.w (σ i) (P.eta (σ k))`. -/
def wContacts {α : Type*} [LinearOrder α] (q : α → ℕ) (S : Finset α) (σ : α → Slot p E) : ℝ :=
  ∑ i ∈ S, ∑ k ∈ S.filter (· < i), (q i : ℝ) * (q k : ℝ) * P.w (σ i) (P.eta (σ k))

theorem wContacts_nonneg {α : Type*} [LinearOrder α] (q : α → ℕ) (S : Finset α)
    (σ : α → Slot p E) : 0 ≤ wContacts P q S σ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (P.w_nonneg ..)

@[simp] theorem wContacts_empty {α : Type*} [LinearOrder α] (q : α → ℕ) (σ : α → Slot p E) :
    wContacts P q ∅ σ = 0 := by simp [wContacts]

theorem wContacts_insert {α : Type*} [LinearOrder α] (q : α → ℕ) (σ : α → Slot p E)
    {S : Finset α} {x : α} (h : ∀ i ∈ S, x < i) :
    wContacts P q (insert x S) σ =
      wContacts P q S σ + wCharge P q S σ (P.eta (σ x) ^ q x) := by
  have hx : x ∉ S := fun hx => lt_irrefl _ (h x hx)
  have he : (insert x S).filter (· < x) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | hk) hlt
    · exact lt_irrefl _ hlt
    · exact (h _ hk).not_gt hlt
  rw [wContacts, Finset.sum_insert hx, he, Finset.sum_empty, zero_add, wContacts, wCharge,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.filter_insert, ite_eq_left (h i hi),
    Finset.sum_insert (fun hm => hx (Finset.mem_filter.mp hm).1), P.w_pow]
  ring

theorem wContacts_filter_pos {α : Type*} [LinearOrder α] (q : α → ℕ) (S : Finset α)
    (σ : α → Slot p E) :
    wContacts P q (S.filter (fun i => 0 < q i)) σ = wContacts P q S σ := by
  unfold wContacts
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk1 hk2 hk2
    · rfl
    · exfalso; exact hk2 hk1.2
    · have hq0 : q k = 0 := by
        by_contra hne
        exact hk1 ⟨by omega, hk2⟩
      simp [hq0]
    · rfl
  · have hq0 : q i = 0 := by omega
    symm
    exact Finset.sum_eq_zero fun k _ => by simp [hq0]

end PrismWeighted

section ArbitraryFrame

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {m j : ℕ} {s : Slot p K} {f g : Strip b} {t : ℝ}

/-! ## Arbitrary-order blocks -/

theorem cancel_block_succ (m j : ℕ) (hj : j + 1 ≤ b.n) (g : Strip b) :
    T.C.star (P.xi m) (T.block I m (j + 1) g) = T.block I m j g := by
  rw [Frame.block, ← Coeff.star_mul, ← pow_succ,
    show b.n - (j + 1) + 1 = b.n - j by omega, Frame.block]

theorem block_mono_order (m : ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) (g : Strip b) :
    T.block I m j₁ g ≤ T.block I m j₂ g :=
  T.C.star_anti (T.stable_F I g) (pow_dvd_pow _ (Nat.sub_le_sub_left h b.n))

theorem block_eq_ker' (hm : m ≤ b.shifts) (hj : j ≤ b.n) (g : Strip b) :
    T.block I m j g = T.C.ker (P.xi m ^ j) (T.F I g) :=
  ((T.full I hm g).ker_pow hj).symm

theorem kill_block' (hm : m ≤ b.shifts) (hj : j ≤ b.n) (g : Strip b) :
    T.C.star (P.xi m ^ j) (T.block I m j g) = ⊥ := by
  rw [block_eq_ker' T I hm hj, Coeff.kill_ker]

theorem cap_block' (hm : m ≤ b.shifts) (hj : j ≤ b.n) (g : Strip b) :
    (T.block I m j g).cap = j * (Module.finrank ℚ K * g.area) := by
  rw [block_eq_ker' T I hm hj, Coeff.cap_ker,
    (T.full I hm g).loss_pow_eq hj, T.loss_xi I hm]

/-! ## Arbitrary-order single-slot jets -/

theorem cancel_jet_succ (s : Slot p K) (j : ℕ) (hj : j + 1 ≤ b.n) (g : Strip b) :
    T.C.star (P.eta s) (T.jet I s (j + 1) g) = T.jet I s j g := by
  rw [Frame.jet, ← Coeff.star_mul, pow_succ, mul_assoc, P.coeta_mul, mul_comm (P.coeta s ^ j),
    Coeff.star_mul, cancel_block_succ T I s.1 j hj, Frame.jet]

theorem jet_mono_order (s : Slot p K) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) (hj₂ : j₂ ≤ b.n) (g : Strip b) :
    T.jet I s j₁ g ≤ T.jet I s j₂ g := by
  induction h with
  | refl => exact le_rfl
  | @step k hle ih =>
    refine (ih (by omega)).trans ?_
    rw [← cancel_jet_succ T I s k hj₂]
    exact T.C.star_le (T.stable_jet I _ _ _) _

theorem jet_eq_ker' (hs : s.1 ≤ b.shifts) (hj : 2 * j ≤ b.n) (g : Strip b) :
    T.jet I s j g = T.C.ker (P.eta s ^ j) (T.F I g) := by
  rw [Frame.jet, Frame.block, ← Coeff.star_mul]
  exact ((T.full I hs g).ker_factor hj (by rw [← mul_pow, P.coeta_mul])).symm

theorem kill_jet' (hs : s.1 ≤ b.shifts) (hj : 2 * j ≤ b.n) (g : Strip b) :
    T.C.star (P.eta s ^ j) (T.jet I s j g) = ⊥ := by
  rw [jet_eq_ker' T I hs hj, Coeff.kill_ker]

theorem star_congr' (hs : s.1 ≤ b.shifts) (hj : 2 * j ≤ b.n) {a c : P.R}
    (hd : P.eta s ^ j ∣ a - c) (g : Strip b) :
    T.C.star a (T.jet I s j g) = T.C.star c (T.jet I s j g) :=
  T.C.star_congr (T.C.kill_dvd (kill_jet' T I hs hj g) hd)

/-- Antitone layered probe at slot `s`: layer `k` (1-indexed `k + 1`) gets profile `f k`. -/
def layered (s : Slot p K) (n : ℕ) (f : ℕ → Strip b) : BProbe L I T.X :=
  (Finset.range n).sup fun k => T.jet I s (k + 1) (f k)

theorem layered_le (s : Slot p K) (n : ℕ) (f : ℕ → Strip b)
    (hanti : ∀ k, k + 1 < n → f (k + 1) ≤ f k) :
    layered T I s n f ≤ T.F I (f 0) := by
  apply Finset.sup_le
  intro k hk
  have hk' : k < n := Finset.mem_range.mp hk
  have hfk : f k ≤ f 0 := by
    clear hk
    induction k with
    | zero => exact le_rfl
    | succ m ih => exact (hanti m hk').trans (ih (by omega))
  exact (T.jet_le I s (k + 1) (f k)).trans (T.F_mono I hfk)

theorem cap_layered (hs : s.1 ≤ b.shifts) (n : ℕ) (hn : 2 * n ≤ b.n) (f : ℕ → Strip b)
    (hanti : ∀ k, k + 1 < n → f (k + 1) ≤ f k) :
    (layered T I s n f).cap = ∑ k ∈ Finset.range n, (f k).area := by
  induction n generalizing f with
  | zero => simp [layered]
  | succ m ih =>
    have h0 : T.jet I s 1 (f 0) ≤ layered T I s (m + 1) f :=
      Finset.le_sup (f := fun k => T.jet I s (k + 1) (f k)) (Finset.mem_range.mpr (Nat.zero_lt_succ m))
    have hf1 : T.jet I s 1 (f 0) = T.C.ker (P.eta s) (T.F I (f 0)) := T.one_eq_ker I hs (f 0)
    have hstar : T.C.star (P.eta s) (layered T I s (m + 1) f) =
        layered T I s m (fun k => f (k + 1)) := by
      unfold layered
      rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.zero_lt_succ m),
        Finset.sup_insert, Coeff.star_sup, T.kill_one I hs, bot_sup_eq,
        Coeff.star_finset_sup]
      have hmap : Finset.Ico (0 + 1) (m + 1) = (Finset.range m).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega
      rw [hmap, Finset.sup_map]
      refine Finset.sup_congr rfl fun k hk => ?_
      have hk' : k < m := Finset.mem_range.mp hk
      exact cancel_jet_succ T I s (k + 1) (by omega) (f (k + 1))
    rw [← T.C.cap_add (P.eta s),
      T.C.ker_interval (hf1.symm.trans_le h0) (layered_le T I s (m + 1) f hanti),
      ← hf1, hstar, T.cap_one I hs,
      ih (by omega) (fun k => f (k + 1)) (fun k hk => hanti (k + 1) (by omega)),
      Finset.sum_range_succ', add_comm]

theorem cap_jet' (hs : s.1 ≤ b.shifts) (hj : 2 * j ≤ b.n) (g : Strip b) :
    (T.jet I s j g).cap = j * g.area := by
  have hEq : layered T I s j (fun _ => g) = T.jet I s j g := by
    cases j with
    | zero =>
      simp [layered, T.jet_zero I hs]
    | succ k =>
      apply le_antisymm
      · apply Finset.sup_le
        intro r hr
        exact jet_mono_order T I s (by have := Finset.mem_range.mp hr; omega) (by omega) g
      · exact Finset.le_sup (f := fun r => T.jet I s (r + 1) g)
          (Finset.mem_range.mpr (Nat.lt_succ_self k))
  rw [← hEq, cap_layered T I hs j hj (fun _ => g) (fun _ _ => le_rfl)]
  simp

theorem cap_star_jet_ge (hs : s.1 ≤ b.shifts) (hj : 2 * j ≤ b.n) (a : P.R) (g : Strip b) :
    j * (T.C.star a (T.jet I s 1 g)).cap ≤ (T.C.star a (T.jet I s j g)).cap := by
  induction j with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul] using cap_nonneg _
  | succ k ih =>
    have h1 : (T.C.star a (T.jet I s 1 g)).cap ≤
        (T.C.ker (P.eta s) (T.C.star a (T.jet I s (k + 1) g))).cap := by
      apply cap_mono
      refine T.C.le_ker.mpr ⟨T.C.star_mono _ (jet_mono_order T I s (by omega) (by omega) g), ?_⟩
      rw [Coeff.star_swap, T.kill_one I hs, Coeff.star_bot]
    conv_rhs => rw [← T.C.cap_add (P.eta s), Coeff.star_swap, cancel_jet_succ T I s k (by omega)]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add (ih (by omega)) h1

theorem le_cap_star_jet' (hs : s.1 ≤ b.shifts) (hj : 2 * j ≤ b.n)
    {a : P.R} (ha : P.ev s a ≠ 0) (g : Strip b) :
    j * (g.tilt (P.w s a)).area ≤ (T.C.star a (T.jet I s j g)).cap := by
  rw [← T.cap_one I hs, ← T.one_scalar I hs ha]
  exact cap_star_jet_ge T I hs hj a g

theorem jet_unit' (hs : s.1 ≤ b.shifts) (hj : 2 * j ≤ b.n)
    {a : P.R} (ha : ‖P.ev s a‖ = 1) (g : Strip b) :
    T.C.star a (T.jet I s j g) = T.jet I s j g := by
  have hn : P.ev s a ≠ 0 := norm_ne_zero_iff.mp (ha.symm ▸ one_ne_zero)
  refine eq_of_cap_le (T.C.star_le (T.stable_jet I _ _ _) _) ?_
  refine le_trans ?_ (le_cap_star_jet' T I hs hj hn g)
  simp [cap_jet' T I hs hj, Prism.w, ha]

/-! ## Mixed-order multi-slot joint jets -/

section MixedJoint

variable {α : Type*} {D : Band} {S : Finset α} {σ : α → Slot p K} {q : α → ℕ} {a : P.R}

/-- Joint probe across slots `σ i` carrying arbitrary orders `q i` under profile `g`. -/
def jointMixed (S : Finset α) (σ : α → Slot p K) (q : α → ℕ) (g : Strip b) : BProbe L I T.X :=
  S.sup fun i => T.jet I (σ i) (q i) g

theorem jointMixed_le (S : Finset α) (σ : α → Slot p K) (q : α → ℕ) (g : Strip b) :
    jointMixed T I S σ q g ≤ T.F I g :=
  Finset.sup_le fun i _ => T.jet_le I (σ i) (q i) g

theorem stable_jointMixed (S : Finset α) (σ : α → Slot p K) (q : α → ℕ) (g : Strip b) :
    (jointMixed T I S σ q g).Stable :=
  stable_finset_sup fun _ _ => T.stable_jet I _ _ _

theorem jointMixed_filter_pos [DecidableEq α] (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts)
    (g : Strip b) :
    jointMixed T I (S.filter (fun i => 0 < q i)) σ q g = jointMixed T I S σ q g := by
  apply le_antisymm
  · exact Finset.sup_mono (Finset.filter_subset _ S)
  · apply Finset.sup_le
    intro i hi
    by_cases hq : 0 < q i
    · exact Finset.le_sup (f := fun i => T.jet I (σ i) (q i) g) (Finset.mem_filter.mpr ⟨hi, hq⟩)
    · have h0 : q i = 0 := by omega
      rw [h0, T.jet_zero I (hs i hi)]
      exact bot_le

theorem loss_jet_le' (hs : s.1 ≤ b.shifts) (hj : 2 * j ≤ b.n) (ha : P.ev s a ≠ 0)
    (hg : g.On D) : T.C.loss a (T.jet I s j g) ≤ D.width * (j * P.w s a) := by
  rw [Coeff.loss, cap_jet' T I hs hj]
  refine (sub_le_sub_left (le_cap_star_jet' T I hs hj ha g) _).trans ?_
  rw [← mul_sub, mul_comm D.width, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Strip.area_sub_tilt_le hg (P.w_nonneg ..))
    (Nat.cast_nonneg _)

theorem loss_jointMixed_le (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts)
    (hq : ∀ i ∈ S, 2 * q i ≤ b.n) (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) (hg : g.On D) :
    T.C.loss a (jointMixed T I S σ q g) ≤ D.width * wCharge P q S σ a := by
  rw [wCharge, Finset.mul_sum]
  exact (T.C.loss_finset_sup S _ (fun _ _ => T.stable_jet I _ _ _) a).trans
    (Finset.sum_le_sum fun i hi => loss_jet_le' T I (hs i hi) (hq i hi) (ha i hi) hg)

theorem exists_complement_mixed_pos (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts)
    (hq₀ : ∀ i ∈ S, 1 ≤ q i) (hq : ∀ i ∈ S, 2 * q i ≤ b.n)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) :
    ∃ c : P.R, (∀ i ∈ S, P.ev (σ i) c ≠ 0) ∧
      wCharge P q S σ a + wCharge P q S σ c =
        (∑ i ∈ S, (q i : ℝ)) * wCharge P q S σ a ∧
      ∀ g, T.C.star (a * c) (jointMixed T I S σ q g) =
        jointMixed T I S σ q (g.tilt (wCharge P q S σ a)) := by
  obtain ⟨z, c, hz, hn, hw, hd⟩ := common_teich_weighted P S σ q a ha
  have dvd i (hi : i ∈ S) : P.eta (σ i) ^ q i ∣ z - a * c :=
    (Finset.dvd_prod_of_mem (fun i => P.eta (σ i) ^ q i) hi).trans hd
  have eq i (hi : i ∈ S) : P.ev (σ i) z = P.ev (σ i) (a * c) := by
    rw [← sub_eq_zero, ← map_sub, P.ker]
    exact (dvd_pow_self _ (by have := hq₀ i hi; omega)).trans (dvd i hi)
  have hc i (hi : i ∈ S) : P.ev (σ i) c ≠ 0 := by
    have := P.teich_ne hz hn (σ i)
    rw [eq i hi, map_mul] at this
    exact right_ne_zero_of_mul this
  refine ⟨c, hc, ?_, ?_⟩
  · rw [wCharge, wCharge, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← mul_add, ← P.w_mul (ha i hi) (hc i hi), Prism.w, ← eq i hi]
    exact congrArg ((q i : ℝ) * ·) (hw (σ i))
  · intro g
    rw [jointMixed, Coeff.star_finset_sup, jointMixed]
    refine Finset.sup_congr rfl fun i hi => ?_
    rw [← star_congr' T I (hs i hi) (hq i hi) (dvd i hi), T.jet_teich I _ _ hz hn, hw, wCharge]

theorem loss_jointMixed_of_pos (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts)
    (hq₀ : ∀ i ∈ S, 1 ≤ q i) (hq : ∀ i ∈ S, 2 * q i ≤ b.n)
    (ht : 0 ≤ t)
    (cap : ∀ g : Strip b, g.High D t →
      (jointMixed T I S σ q g).cap = (∑ i ∈ S, (q i : ℝ)) * g.area - D.width * t)
    (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0) (hg : g.High D (t + wCharge P q S σ a)) :
    T.C.loss a (jointMixed T I S σ q g) = D.width * wCharge P q S σ a := by
  obtain ⟨c, hc, eq, star⟩ := exists_complement_mixed_pos T I hs hq₀ hq ha
  have hn := wCharge_nonneg P q S σ a
  apply (loss_jointMixed_le T I hs hq ha hg.1).antisymm
  apply le_of_add_le_add_right (a := D.width * wCharge P q S σ c)
  calc
    _ = T.C.loss (a * c) (jointMixed T I S σ q g) := by
      rw [← mul_add, eq, Coeff.loss, star,
        cap _ (hg.mono (le_add_of_nonneg_right hn)), cap _ (hg.tilt hn),
        sub_sub_sub_cancel_right, ← mul_sub,
        Strip.area_sub_tilt_eq (hg.mono (le_add_of_nonneg_left ht)) hn]
      ring
    _ ≤ _ := (T.C.loss_mul (stable_jointMixed T I _ _ _ _) ..).trans
      (add_le_add le_rfl (loss_jointMixed_le T I hs hq hc hg.1))

theorem peel_mixed [DecidableEq α] {x : α}
    (hx : (σ x).1 ≤ b.shifts) (hqx : 2 * q x ≤ b.n) (S : Finset α) (g : Strip b) :
    (jointMixed T I (insert x S) σ q g).cap =
      (T.C.star (P.eta (σ x) ^ q x) (jointMixed T I S σ q g)).cap + (q x : ℝ) * g.area := by
  have he : jointMixed T I (insert x S) σ q g =
      T.jet I (σ x) (q x) g ⊔ jointMixed T I S σ q g := Finset.sup_insert
  rw [← T.C.cap_add (P.eta (σ x) ^ q x), T.C.ker_interval ?_ (jointMixed_le T I (insert x S) σ q g),
    ← jet_eq_ker' T I hx hqx, cap_jet' T I hx hqx, he,
    Coeff.star_sup, kill_jet' T I hx hqx, bot_sup_eq]
  rw [he, ← jet_eq_ker' T I hx hqx]
  exact le_sup_left

variable [LinearOrder α]

/-- Joint capacity for positive-order distinct slots carrying arbitrary orders `q i`. -/
theorem cap_jointMixed_pos (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (inj : Set.InjOn σ S)
    (hq₀ : ∀ i ∈ S, 1 ≤ q i) (hq : ∀ i ∈ S, 2 * q i ≤ b.n)
    (hg : g.High D (wContacts P q S σ)) :
    (jointMixed T I S σ q g).cap =
      (∑ i ∈ S, (q i : ℝ)) * g.area - D.width * wContacts P q S σ := by
  induction S using Finset.induction_on_min generalizing g with
  | empty => simp [jointMixed]
  | insert x S hx ih =>
    have sub := Finset.subset_insert x S
    have mx := Finset.mem_insert_self x S
    have nx : x ∉ S := fun h => lt_irrefl _ (hx x h)
    have shifts := fun i hi => hs i (sub hi)
    have hq₀' := fun i hi => hq₀ i (sub hi)
    have hq' := fun i hi => hq i (sub hi)
    have ih' g := @ih g shifts (inj.mono sub) hq₀' hq'
    have nz i (hi : i ∈ S) : P.ev (σ i) (P.eta (σ x) ^ q x) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ (P.ev_eta_ne (fun he => (hx i hi).ne (inj mx (sub hi) he.symm)))
    rw [wContacts_insert P q σ hx] at hg ⊢
    have pos := wContacts_nonneg P q S σ
    rw [peel_mixed T I (hs x mx) (hq x mx), Coeff.cap_star,
      loss_jointMixed_of_pos T I shifts hq₀' hq' pos ih' nz hg,
      ih' _ (hg.mono (le_add_of_nonneg_right (wCharge_nonneg ..))),
      Finset.sum_insert nx]
    ring

/-- Joint capacity for arbitrary nonnegative integer orders `q : α → ℕ` (zeros allowed!). -/
theorem cap_jointMixed (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (inj : Set.InjOn σ S)
    (hq : ∀ i ∈ S, 2 * q i ≤ b.n)
    (hg : g.High D (wContacts P q S σ)) :
    (jointMixed T I S σ q g).cap =
      (∑ i ∈ S, (q i : ℝ)) * g.area - D.width * wContacts P q S σ := by
  let S' := S.filter (fun i => 0 < q i)
  have hsub : S' ⊆ S := Finset.filter_subset _ S
  have hsum : (∑ i ∈ S', (q i : ℝ)) = ∑ i ∈ S, (q i : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · have : q i = 0 := by omega
      simp [this]
  rw [← wContacts_filter_pos P q S σ] at hg ⊢
  rw [← jointMixed_filter_pos T I hs g]
  rw [cap_jointMixed_pos T I (fun i hi => hs i (hsub hi)) (inj.mono hsub)
    (fun i hi => (Finset.mem_filter.mp hi).2) (fun i hi => hq i (hsub hi)) hg, hsum]

/-- Joint capacity with scalar pull `a` for arbitrary nonnegative integer orders `q : α → ℕ`. -/
theorem cap_star_jointMixed (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (inj : Set.InjOn σ S)
    (hq : ∀ i ∈ S, 2 * q i ≤ b.n)
    (ha : ∀ i ∈ S, 0 < q i → P.ev (σ i) a ≠ 0)
    (hg : g.High D (wContacts P q S σ + wCharge P q S σ a)) :
    (T.C.star a (jointMixed T I S σ q g)).cap =
      (∑ i ∈ S, (q i : ℝ)) * g.area -
        D.width * (wContacts P q S σ + wCharge P q S σ a) := by
  let S' := S.filter (fun i => 0 < q i)
  have hsub : S' ⊆ S := Finset.filter_subset _ S
  have hsum : (∑ i ∈ S', (q i : ℝ)) = ∑ i ∈ S, (q i : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · have : q i = 0 := by omega
      simp [this]
  rw [← wContacts_filter_pos P q S σ, ← wCharge_filter_pos P q S σ a] at hg ⊢
  rw [← jointMixed_filter_pos T I hs g]
  have pos := wContacts_nonneg P q S' σ
  have hs' : ∀ i ∈ S', (σ i).1 ≤ b.shifts := fun i hi => hs i (hsub hi)
  have hq₀' : ∀ i ∈ S', 0 < q i := fun i hi => (Finset.mem_filter.mp hi).2
  have hq' : ∀ i ∈ S', 2 * q i ≤ b.n := fun i hi => hq i (hsub hi)
  have ha' : ∀ i ∈ S', P.ev (σ i) a ≠ 0 := fun i hi => ha i (hsub hi) (hq₀' i hi)
  rw [Coeff.cap_star,
    loss_jointMixed_of_pos T I hs' hq₀' hq' pos
      (fun _ => cap_jointMixed_pos T I hs' (inj.mono hsub) hq₀' hq') ha' hg,
    cap_jointMixed_pos T I hs' (inj.mono hsub) hq₀' hq'
      (hg.mono (le_add_of_nonneg_right (wCharge_nonneg ..))),
    hsum]
  ring

end MixedJoint
end ArbitraryFrame
end TwoBand.Jets

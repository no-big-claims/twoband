import TwoBand.Calibration.CorrectedDigits

/-!
Period completion, §7.4. Compare the actual prices for an independent
digit added at one leaf. The pre-existing variables need not all belong
to that leaf. The cost of the restored markers is charged separately.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration
open Real NumberField Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical

namespace Period

variable {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ T : ℝ} {I : Sector}
    {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y}

theorem cost_joint [Profiles] {b : TestPrice K} (hb : b.At v κ)
    (t : Test K A) (q : Test K (A.prod B))
    (d : ∀ L : ScaledModel v κ, Read L.series (fun _ => B)) (D : ℝ)
    (hd : ∀ L, (d L).cost = Asymptotic.const L.U D)
    (hr : ∀ (L : ScaledModel v κ) (W : World L.series) (x : W.Val (fun _ => X × Y)),
      W.Sees (q.read L) x → W.Sees (t.read L) (fun i w => (x i w).1) ∧
        W.Sees (d L) (fun i w => (x i w).2)) :
    b.cost t + D ≤ b.cost q := by
  transfer_price hb
  intro L
  reduce_test_cost L
  rw [← hd L, ← Read.cost_prod]
  apply Read.cost_mono
  apply Read.le_iff.mpr
  intro W x h
  obtain ⟨hl,hr'⟩ := hr L W x h
  exact World.sees_sup.mpr ⟨(World.sees_comap (.of_forall fun _ => Env.local_fst)).mpr
    ⟨h.assigns,hl⟩, (World.sees_comap (.of_forall fun _ => Env.local_snd)).mpr ⟨h.assigns,hr'⟩⟩

structure Marker (K : Type) [Field K] [NumberField K] where
  g : 𝓞 K →+* 𝓞 K
  D : Band

def test {z : X → 𝓞 K} (hz : A.Typed I z) (m : Marker K) (T : ℝ) : Test K A :=
  Test.win (Win.marker I (m.g ∘ z) (hz.post m.g)) m.D T

omit [Finite X] [Nonempty X] in
@[simp] theorem pure {z : X → 𝓞 K} (hz : A.Typed I z) (m : Marker K) (T : ℝ) :
    (test hz m T).Pure := by
  exact (Test.all_win _ _ _ _).mpr ⟨rfl,rfl⟩

theorem sees {z : X → 𝓞 K} {hz : A.Typed I z} {m : Marker K}
    {L : ScaledModel v κ} {W : World L.series} {x : W.Val (fun _ => X)} :
    W.Sees ((test hz m T).read L) x ↔ W.Assigns (fun _ => A) x ∧
      L.RealizesProfile W (.full I) (rise 0 T (m.D : Set ℝ)) (fun a w => m.g (z (x a w))) := by
  rw [test, Test.read_win, Win.slope_one (by rfl), Win.sees_read, Band.lid_zero]
  rfl

variable {U : Type} [Fintype U]

def stack {z : X → 𝓞 K} (hz : A.Typed I z) (old : U → Marker K) (T : ℝ) : Test K A :=
  ∑ i, test hz (old i) T

/-- Only the old windows pay the loss in height. Any additional
instructions on the old variables are left at full depth. -/
theorem trim_ub (L : ScaledModel v κ) [L.WindowLaws]
    {z : X → 𝓞 K} (hz : A.Typed I z) (old : U → Marker K)
    {r : ℝ} (hr : 0 ≤ r) :
    ((stack hz old T).read L).UB ((stack hz old (T-r)).read L)
      (Asymptotic.const L.U (∑ i, I.mass * (old i).D.len * r)) := by
  rw [stack, stack, Test.read_sum, Test.read_sum, map_sum]
  apply Read.ub_finset_sup
  intro i _
  rw [test, test, Test.read_win, Test.read_win]
  simpa only [sub_sub_cancel] using!
    (Win.read_ub L (Win.marker I _ (hz.post (old i).g)) (D := (old i).D)
      (s := (Win.marker I _ (hz.post (old i).g)).slope v κ) (sub_le_self T hr))

/-! One row for each scalar input. Rows can have distinct sectors,
frequency bands and digit ideals. All the old signals are allowed
to depend on the same variables, subject only to their sector labels. -/
structure Row (K X : Type) [Field K] [NumberField K] (A : Env X) where
  I : Sector
  z : X → 𝓞 K
  typed : A.Typed I z
  P : Ideal (𝓞 K)
  finite : Finite (𝓞 K ⧸ P)
  c : 𝓞 K
  rep : (𝓞 K ⧸ P) → 𝓞 K
  hrep : ∀ a, Ideal.Quotient.mk P (rep a) = a
  n : ℕ
  old : Fin n → Marker K
  k : ℕ
  g : Fin k → 𝓞 K →+* 𝓞 K
  s : Fin k → Finset ℕ
  D : Fin k → ℕ → Band

namespace Row
variable (r : Row K X A)

abbrev Digit := 𝓞 K ⧸ r.P
instance : Finite r.Digit := r.finite

structure Good (v : FinPlace K) (κ T M : ℝ) (p : ℕ := v.resPrime.val) : Prop where
  hP : r.P = ⨅ j, v.asIdeal.comap (r.g j)
  hp : r.c ∈ r.P
  hdiv : r.c ∣ (p : 𝓞 K)
  hcov : ∀ j, Covers (v.resPrime.val : ℝ) (⋃ i ∈ r.s j, (r.D j i : Set ℝ))
  hT : ∀ j i, i ∈ r.s j → ∀ u ∈ r.D j i, u * T ≤ κ * Real.log (v.resPrime.val : ℝ)
  hM : ∀ j, ∀ u ∈ (r.old j).D, M ≤ u

def change (f : Y → r.Digit) (x : X × Y) : 𝓞 K := r.c * r.z x.1 + r.rep (f x.2)

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] in
theorem change_typed {f : Y → r.Digit} (hf : B.Typed r.I f) :
    (A.prod B).Typed r.I (r.change f) := by
  intro x y he
  unfold change
  rw [r.typed he.1, hf he.2]

def enlarged {f : Y → r.Digit} (hf : B.Typed r.I f) (T : ℝ) : Test K (A.prod B) :=
  stack (r.change_typed hf) r.old T +
    ∑ j, ∑ i ∈ r.s j, test (r.change_typed hf) ⟨r.g j, r.D j i⟩ T

def original (T : ℝ) := stack r.typed r.old T

theorem recover_supported {p : ℕ} (hunit : ∃ N : ℕ, Nat.Coprime N v.resPrime.val ∧ p = v.resPrime.val * N)
    {f : Y → r.Digit} {hf : B.Typed r.I f}
    {M : ℝ} (hM : 0 < M) (hg : r.Good v κ T M p) (he : v.e = 1) (hres : v.f = 1)
    {L : ScaledModel v κ} [L.WindowLaws] {W : World L.series}
    {x : W.Val (fun _ => X × Y)}
    (hw : W.Sees ((r.enlarged hf T).read L) x) :
    W.Sees ((r.original (T - κ * log (v.resPrime.val : ℝ) / M)).read L)
        (fun i w => (x i w).1) ∧
      W.Has (Probe.tap (up T) : Probe L.series r.I _)
        (fun i w => f (x i w).2 : W.Val (fun _ => r.Digit)) := by
  have ha := hw.assigns
  rw [enlarged, Test.read_add, World.sees_sup, stack, Test.read_sum, Test.read_sum] at hw
  let Z := Set.range r.z × r.Digit
  let y (a : X × Y) : Z := (Set.rangeFactorization r.z a.1, f a.2)
  have hy : (A.prod B).Typed r.I y := by
    intro a b hab
    exact Prod.ext (Subtype.ext (r.typed hab.1)) (hf hab.2)
  let : Fintype Z := Fintype.ofFinite _
  have hd := period_digit (v := v) (L := L) (T := T) r.g r.P hg.hP r.c hg.hp
    (fun a : Z => a.1.val) Prod.snd r.rep r.hrep he hres r.s
    (fun j i => (r.D j i : Set ℝ)) (fun j i _ => (r.D j i).isBand)
    hg.hcov hg.hT (ha.typed (.of_forall fun _ => hy)) (ha.zero.map (fun _ => y)) (by
      intro j i hi
      have hh := (World.sees_finset_sup.mp hw.2).2 j (Finset.mem_univ _)
      rw [Test.read_sum] at hh
      exact (sees.mp ((World.sees_finset_sup.mp hh).2 i hi)).2)
  refine ⟨?_,hd⟩
  rw [original, stack, Test.read_sum, World.sees_finset_sup]
  have hx : W.Assigns (fun _ => A) (fun i w => (x i w).1) := by
    exact ha.map (.of_forall fun _ => Env.local_fst)
  refine ⟨hx,fun j hj => sees.mpr ⟨hx,?_⟩⟩
  let g := (r.old j).g
  obtain ⟨N,hN,rfl⟩ := hunit
  have hdiv : g r.c ∣ (v.resPrime.val : 𝓞 K) * N := by simpa using map_dvd g hg.hdiv
  have hwin := (sees.mp ((World.sees_finset_sup.mp hw.1).2 j hj)).2
  refine restore_marker_mul (L := L) hM (r.old j).D.isBand (hg.hM j) hN hdiv
    (hd.typed.map (fun _ a => g (r.rep a)))
    (ha.zero.map (fun _ a => g (r.rep (f a.2))))
    ((World.has_tap.mp hd).2.map (fun _ a => g (r.rep a))) ?_
  simpa only [change, map_add, map_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using! hwin

theorem recover {f : Y → r.Digit} {hf : B.Typed r.I f}
    {M : ℝ} (hM : 0 < M) (hg : r.Good v κ T M) (he : v.e = 1) (hres : v.f = 1)
    {L : ScaledModel v κ} [L.WindowLaws] {W : World L.series}
    {x : W.Val (fun _ => X × Y)}
    (hw : W.Sees ((r.enlarged hf T).read L) x) :
    W.Sees ((r.original (T - κ * log (v.resPrime.val : ℝ) / M)).read L)
        (fun i w => (x i w).1) ∧
      W.Has (Probe.tap (up T) : Probe L.series r.I _)
        (fun i w => f (x i w).2 : W.Val (fun _ => r.Digit)) :=
  r.recover_supported ⟨1,Nat.coprime_one_left _, (Nat.mul_one _).symm⟩ hM hg he hres hw

end Row

section Many

variable {F : Type} [Fintype F] (R : F → Row K X A)

abbrev Digits := (l : F) → (R l).Digit
def tags : Env (Digits R) := Env.pi fun l => Env.atom (R l).I (R l).Digit

omit [Finite X] [Nonempty X] in
theorem component (l : F) : (tags R).Typed (R l).I (fun d => d l) :=
  fun _ _ h => h l le_rfl

def before (T : ℝ) : Test K A := ∑ l, (R l).original T

def afterStep (T : ℝ) : Test K (A.prod (tags R)) :=
  ∑ l, (R l).enlarged (component R l) T

def capacity (T : ℝ) : ℝ :=
  ∑ l, (R l).I.mass * T * log (Nat.card (R l).Digit : ℝ)

def restoration (r : ℝ) : ℝ :=
  ∑ l, ∑ i, (R l).I.mass * ((R l).old i).D.len * r

theorem trim [Profiles] {b : TestPrice K} (hb : b.At v κ) (t : Test K A)
    {r : ℝ} (hr : 0 ≤ r) :
    b.cost (before R T + t) ≤ b.cost (before R (T-r) + t) + restoration R r := by
  apply hb.cost_le_of_ub
  intro L
  rw [before, before, Test.read_add, Test.read_add, Test.read_sum, Test.read_sum,
    restoration, map_sum]
  exact (Read.ub_finset_sup fun j _ => trim_ub L (R j).typed (R j).old hr).sup_right _

/-- The extra instructions can involve the new digits. This is the one
interface needed for passing an output test through a change of inputs. -/
def Supplies (v : FinPlace K) (κ T : ℝ) (t : Test K A) (q : Test K (A.prod (tags R))) : Prop :=
  ∀ (L : ScaledModel v κ) (W : World L.series) (x : W.Val (fun _ => X × Digits R)),
    W.Sees (q.read L) x →
    (∀ l, W.Has (Probe.tap (up T) : Probe L.series (R l).I _)
      (fun i w => (x i w).2 l : W.Val (fun _ => (R l).Digit))) →
    W.Sees (t.read L) (fun i w => (x i w).1)

theorem supplies_pull (v : FinPlace K) (κ T : ℝ) (t : Test K A) :
    Supplies R v κ T t (t.pull Env.local_fst) := by
  intro L W x h _
  rw [Test.read_pull] at h
  exact ((World.sees_comap (.of_forall fun _ => Env.local_fst)).mp h).2

theorem joint [Profiles] {b : TestPrice K} (hb : b.At v κ)
    {M : ℝ} (hM : 0 < M) (hT : 0 ≤ T) (hg : ∀ l, (R l).Good v κ T M)
    (he : v.e = 1) (hf : v.f = 1)
    {t : Test K A} {q : Test K (A.prod (tags R))} (hs : Supplies R v κ T t q) :
    b.cost (before R (T - κ * log (v.resPrime.val : ℝ) / M) + t) + capacity R T ≤
      b.cost (afterStep R T + q) := by
  apply cost_joint hb _ _ (fun L => Read.tap (up T) (fun _ => id))
  · intro L
    rw [tags, Read.cost_tap_id_pi (A := fun l _ => Env.atom (R l).I (R l).Digit),
      capacity, map_sum]
    exact Finset.sum_congr rfl fun _ _ => Read.cost_tap_id_atom_up hT
  intro L W x h
  have ha := h.assigns
  rw [Test.read_add, World.sees_sup, afterStep, Test.read_sum, World.sees_finset_sup] at h
  have hh (l : F) := (R l).recover hM (hg l) he hf (h.1.2 l (Finset.mem_univ _))
  have hq := hs L W x h.2 (fun l => (hh l).2)
  rw [Test.read_add, World.sees_sup, before, Test.read_sum, World.sees_finset_sup]
  refine ⟨⟨⟨hq.assigns,fun l _ => (hh l).1⟩,hq⟩, World.sees_tap.mpr ⟨?_,?_⟩⟩
  · exact ha.map (.of_forall fun _ => Env.local_snd)
  · exact World.at_pi.mpr fun l => (World.has_tap.mp (hh l).2).2

/-- A global automorphism is more than we need. Its induced map on
the residue field is onto already because it fixes the prime field. -/
theorem card_comap (hf : v.f = 1) (g : 𝓞 K →+* 𝓞 K) :
    Nat.card (𝓞 K ⧸ v.asIdeal.comap g) = v.resPrime.val := by
  let f (a : Fin v.resPrime.val) : 𝓞 K ⧸ v.asIdeal :=
    Ideal.Quotient.mk v.asIdeal (a.val : 𝓞 K)
  have hi : Function.Injective f := by
    intro a b hab
    have h := Ideal.Quotient.eq.mp hab.symm
    have hm : a.val ≡ b.val [MOD v.resPrime.val] := by
      rw [Nat.modEq_iff_dvd, ← v.intCast_mem]
      simpa only [Int.cast_sub, Int.cast_natCast] using h
    exact Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt a.isLt,
      Nat.mod_eq_of_lt b.isLt] using hm)
  have hs := ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hi,by rw [Nat.card_fin,card_split hf]⟩).2
  have hb : Function.Bijective (Ideal.quotientMap v.asIdeal g le_rfl) := by
    refine ⟨Ideal.quotientMap_injective, fun y => ?_⟩
    obtain ⟨a,rfl⟩ := hs y
    exact ⟨Ideal.Quotient.mk _ (a.val : 𝓞 K),by simp [f]⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hb)).trans (card_split hf)

omit [Finite X] [Nonempty X] in
/-- In the principal case the divisor bound on the multiplier is automatic. -/
theorem principal (r : Row K X A) (v : FinPlace K)
    (hP : r.P = ⨅ j, v.asIdeal.comap (r.g j)) (hgen : r.P = Ideal.span {r.c}) :
    r.c ∈ r.P ∧ r.c ∣ (v.resPrime.val : 𝓞 K) := by
  refine ⟨by rw [hgen, Ideal.mem_span_singleton], ?_⟩
  rw [← Ideal.mem_span_singleton, ← hgen, hP, Ideal.mem_iInf]
  intro j
  change r.g j (v.resPrime.val : 𝓞 K) ∈ v.asIdeal
  rw [map_natCast]
  exact v.resPrime_mem

def independent (r : Row K X A) (v : FinPlace K) : Prop :=
  Pairwise (Function.onFun IsCoprime fun j => v.asIdeal.comap (r.g j))

omit [Finite X] [Nonempty X] in
theorem volume (r : Row K X A) {M : ℝ} {p : ℕ} (hg : r.Good v κ T M p)
    (hf : v.f = 1) (hi : independent r v) :
    log (Nat.card r.Digit : ℝ) = r.k * log (v.resPrime.val : ℝ) := by
  unfold Row.Digit
  rw [hg.hP, Nat.card_congr (Ideal.quotientInfRingEquivPiQuotient _ hi).toEquiv, Nat.card_pi]
  simp only [card_comap hf, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow]

/-- Errors independent of the number and heights of the output taps. -/
theorem cold [Profiles] (P : System K) (hκ : 0 < κ)
    {M m : ℝ} (hM : 0 < M) (hm : 0 < m) (hT : 0 ≤ T)
    (hg : ∀ l, (R l).Good v κ T M) (he : v.e = 1) (hf : v.f = 1)
    {t : Test K A} {q : Test K (A.prod (tags R))} (ht : t.Taps) (hq : q.Taps)
    (hs : Supplies R v κ T t q) {C C' δ : ℝ} (hC : C' - C ≤ capacity R T + δ) :
    (P.C.cost (before R T + t) - C) / m -
      (κ * ((before R T).fee / v.place.weight) +
        restoration R (κ * log (v.resPrime.val : ℝ) / M) + δ) / m ≤
      (P.C.cost (afterStep R T + q) - C') / m := by
  have ha : (before R T + t).Pure := by
    refine (Test.all_add _ _ _).mpr ⟨?_,ht.pure⟩
    unfold before Row.original stack
    exact (Test.all_sum ..).mpr fun _ _ => (Test.all_sum ..).mpr fun _ _ => pure _ _ _
  have hb : (afterStep R T + q).Pure := by
    refine (Test.all_add _ _ _).mpr ⟨?_,hq.pure⟩
    unfold afterStep Row.enlarged stack
    refine (Test.all_sum ..).mpr fun _ _ => (Test.all_add ..).mpr ⟨?_,?_⟩
    · exact (Test.all_sum ..).mpr fun _ _ => pure _ _ _
    · exact (Test.all_sum ..).mpr fun _ _ => (Test.all_sum ..).mpr fun _ _ => pure _ _ _
  have hlog : 0 ≤ log (v.resPrime.val : ℝ) :=
    log_nonneg (by exact_mod_cast v.resPrime.property.one_lt.le)
  have hj := joint R (P.W_transfer v hκ) hM hT hg he hf hs
  have ht' := trim R (T := T) (P.W_transfer v hκ) t
    (div_nonneg (mul_nonneg hκ.le hlog) hM.le)
  rw [← add_zero (before R T).fee, ← ht.fee, ← map_add]
  exact period_step P ha hb v hκ hm (by linarith) hC

/-- Total nominal debit for the newly added markers. The lengths
are nominal, so rounding and enlargement can be paid separately. -/
def debit (T : ℝ) (len : ∀ l, Fin (R l).k → ℕ → ℝ) : ℝ :=
  ∑ l, (R l).I.mass * T * ∑ j, ∑ i ∈ (R l).s j, len l j i

omit [Finite X] [Nonempty X] in
theorem debit_le {M : ℝ} {p : ℕ} (hg : ∀ l, (R l).Good v κ T M p) (hf : v.f = 1)
    (hi : ∀ l, independent (R l) v) (hT : 0 ≤ T)
    {len : ∀ l, Fin (R l).k → ℕ → ℝ} {ε : ℝ}
    (hlen : ∀ l j, ∑ i ∈ (R l).s j, len l j i ≤ log (v.resPrime.val : ℝ) + ε) :
    debit R T len ≤ capacity R T + ∑ l, (R l).I.mass * T * ((R l).k * ε) := by
  rw [debit, capacity, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  rw [volume (R l) (hg l) hf (hi l), ← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (R l).I.mass_pos.le hT)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hlen l j)

theorem step [Profiles] (P : System K) (hκ : 0 < κ)
    {M m : ℝ} (hM : 0 < M) (hm : 0 < m) (hT : 0 ≤ T)
    (hg : ∀ l, (R l).Good v κ T M) (he : v.e = 1) (hf : v.f = 1)
    (hi : ∀ l, independent (R l) v)
    {t : Test K A} {q : Test K (A.prod (tags R))} (ht : t.Taps) (hq : q.Taps)
    (hs : Supplies R v κ T t q) {len : ∀ l, Fin (R l).k → ℕ → ℝ} {ε : ℝ}
    (hlen : ∀ l j, ∑ i ∈ (R l).s j, len l j i ≤ log (v.resPrime.val : ℝ) + ε) (C : ℝ) :
    (P.C.cost (before R T + t) - C) / m -
      (κ * ((before R T).fee / v.place.weight) +
        restoration R (κ * log (v.resPrime.val : ℝ) / M) +
        ∑ l, (R l).I.mass * T * ((R l).k * ε)) / m ≤
      (P.C.cost (afterStep R T + q) - (C + debit R T len)) / m := by
  apply cold R P hκ hM hm hT hg he hf ht hq hs
  rw [add_sub_cancel_left]
  exact debit_le R hg hf hi hT hlen

end Many

end Period
end TwoBand.Calibration

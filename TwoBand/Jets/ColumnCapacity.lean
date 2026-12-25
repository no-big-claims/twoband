import TwoBand.Jets.TruncWittScale
import TwoBand.Jets.MultiLayerPack
import OAI.NumberTheory.Beal.Jets.Main

/-!
# M1.3b · Column Capacity (`spectral-main.tex` §6.3, `lem:B1columns`)

Establishes:
- `kerMap`, `kerFamily`: general correction kernel `P.raw.transfer f (Probe.tap 0)` for arbitrary
  families of homomorphisms (`def:B1correction` & `eq:B1kill`).
- `ColumnFrame`: abstract Witt-frame axiomatization capturing `B_L` (`Build.base`) and `B_L^E`,
  proving **`lem:B1columns`**:
  - `le_K_submod`: independence of generating sets and `A_inf`-lifts for `K_U`.
  - `cap_K_submod`: `cap K_U = R_I * wlen (D^r ⧸ U)` (`eq:B1columns`).
  - `K_submod_sup`: `K_{U ⊔ U'} = K_U ⊓ K_{U'}`.
  - `K_submod_inf`: `K_{U ⊓ U'} = K_U ⊔ K_{U'}`.
  - `K_submod_pull`: `M^* K_U = K_{M̄⁻¹(U)}`.
- `loss_p_base`: exact `p`-multiplication loss `g.area` on one copy of `Build.base Z hκ b I g`
  (deduced from `MultiLayerPack.loss_p_F` by dividing by `finrank ℚ K`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Jets

open scoped Classical BigOperators OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open OAI.NumberTheory.Transcendence.Arith NumberField Filter

/-! ## General correction kernel `kerMap` and `kerFamily` (`def:B1correction`, `eq:B1kill`) -/

section KerMap

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X Y Z : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]

/-- Largest subprobe of `P` killed by pulling along `f` (`def:B1correction`). -/
def kerMap (f : ∀ i, Y i →+ X i) (P : BProbe L I X) : BProbe L I X :=
  ⟨P.raw.transfer f (Probe.tap 0),
    (Probe.le_transfer_iff f P.raw (Probe.tap 0) le_rfl).mpr ⟨P.floor, (Probe.pull_tap ..).le⟩,
    bd_of_le (Probe.transfer_le f P.raw (Probe.tap 0))⟩

theorem le_kerMap {A P : BProbe L I X} {f : ∀ i, Y i →+ X i} :
    A ≤ kerMap f P ↔ A ≤ P ∧ A.pull f = ⊥ := by
  rw [← le_bot_iff]
  exact Probe.le_transfer_iff f P.raw A.raw le_rfl

theorem kerMap_le (f : ∀ i, Y i →+ X i) (P : BProbe L I X) : kerMap f P ≤ P :=
  (le_kerMap.mp le_rfl).1

@[simp] theorem pull_kerMap (f : ∀ i, Y i →+ X i) (P : BProbe L I X) :
    (kerMap f P).pull f = ⊥ :=
  (le_kerMap.mp le_rfl).2

theorem kerMap_mono (f : ∀ i, Y i →+ X i) {P Q : BProbe L I X} (h : P ≤ Q) :
    kerMap f P ≤ kerMap f Q :=
  le_kerMap.mpr ⟨(kerMap_le f P).trans h, pull_kerMap f P⟩

/-- Exact capacity drop `eq:B1kill`: `cap (kerMap f P) = cap P - cap (P.pull f)`. -/
theorem cap_kerMap (f : ∀ i, Y i →+ X i) (P : BProbe L I X) :
    (kerMap f P).cap = P.cap - (P.pull f).cap := by
  rw [← defect_bot (P.pull f)]
  apply scale_inj u I
  rw [map_sub, scale_cap, scale_cap, scale_defect]
  exact Probe.len_transfer f P.raw le_rfl

theorem cap_pull_add_cap_kerMap (f : ∀ i, Y i →+ X i) (P : BProbe L I X) :
    (P.pull f).cap + (kerMap f P).cap = P.cap := by
  rw [cap_kerMap, add_sub_cancel]

/-- Sum of a finite family of homomorphisms `f : Fin m → ∀ i, Y i →+ X i`. -/
def sumHom {m : ℕ} (f : Fin m → ∀ i, Y i →+ X i) (i : ι) : (Fin m → Y i) →+ X i where
  toFun y := ∑ k : Fin m, f k i (y k)
  map_zero' := by simp
  map_add' y₁ y₂ := by simp [Finset.sum_add_distrib]

theorem pull_sumHom_eq_bot_iff {m : ℕ} (f : Fin m → ∀ i, Y i →+ X i) (A : BProbe L I X) :
    A.pull (sumHom f) = ⊥ ↔ ∀ k : Fin m, A.pull (f k) = ⊥ := by
  constructor
  · intro h k
    let inj : ∀ i, Y i →+ (Fin m → Y i) := fun _ =>
      { toFun := fun y j => if j = k then y else 0
        map_zero' := by ext j; simp
        map_add' := fun a b => by ext j; by_cases hjk : j = k <;> simp [hjk] }
    have hcomp : ∀ i y, sumHom f i (inj i y) = f k i y := fun i y => by
      simp only [sumHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, inj]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have h1 : A.pull (f k) = (A.pull (sumHom f)).pull inj := by
      rw [pull_pull]
      exact pull_congr A (Eventually.of_forall fun i y => (hcomp i y).symm)
    rw [h1, h, pull_bot]
  · intro h
    have hind : ∀ (n : ℕ) (g : Fin n → ∀ i, Y i →+ X i),
        (∀ k, A.pull (g k) = ⊥) → A.pull (sumHom g) = ⊥ := by
      intro n
      induction n with
      | zero =>
        intro g _
        refine (pull_congr A (Eventually.of_forall fun i y => ?_)).trans (pull_zero A)
        simp [sumHom]
      | succ n ih =>
        intro g hg
        let g0 : ∀ i, (Fin (n + 1) → Y i) →+ X i :=
          fun i => (g 0 i).comp (Pi.evalAddMonoidHom (fun _ => Y i) 0)
        let gTail : ∀ i, (Fin (n + 1) → Y i) →+ X i :=
          fun i => (sumHom (fun k : Fin n => g k.succ) i).comp
            ⟨⟨fun y k => y k.succ, rfl⟩, fun _ _ => rfl⟩
        have hsplit : ∀ i y, sumHom g i y = g0 i y + gTail i y := fun i y => by
          simp only [sumHom, g0, gTail, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.coe_comp,
            Function.comp_apply, Pi.evalAddMonoidHom_apply]
          exact Fin.sum_univ_succ fun k => g k i (y k)
        have h0 : A.pull g0 = ⊥ := by
          rw [show g0 = fun i => (g 0 i).comp (Pi.evalAddMonoidHom _ 0) from rfl, ← pull_pull,
            hg 0, pull_bot]
        have ht : A.pull gTail = ⊥ := by
          rw [show gTail = fun i => (sumHom (fun k : Fin n => g k.succ) i).comp
            ⟨⟨fun y k => y k.succ, rfl⟩, fun _ _ => rfl⟩ from rfl, ← pull_pull,
            ih (fun k => g k.succ) (fun k => hg k.succ), pull_bot]
        refine le_bot_iff.mp ?_
        have hle := (pull_congr A (Eventually.of_forall hsplit)).le.trans (pull_add_le A g0 gTail)
        rwa [h0, ht, bot_sup_eq] at hle
    exact hind m f h

/-- Largest subprobe of `P` killed by every homomorphism in a finite family `f`. -/
def kerFamily {m : ℕ} (f : Fin m → ∀ i, Y i →+ X i) (P : BProbe L I X) : BProbe L I X :=
  kerMap (sumHom f) P

theorem le_kerFamily {m : ℕ} {f : Fin m → ∀ i, Y i →+ X i} {A P : BProbe L I X} :
    A ≤ kerFamily f P ↔ A ≤ P ∧ ∀ k : Fin m, A.pull (f k) = ⊥ := by
  rw [kerFamily, le_kerMap, pull_sumHom_eq_bot_iff]

lemma has_finset_sup_pull {α : Type*} (s : Finset α) (P : BProbe L I Y)
    (f : α → ∀ i, X i →+ Y i) {W : World L} {x : W.Val X} :
    W.Has (s.sup fun d => P.pull (f d)).raw x ↔
      W.Has (Probe.tap 0 : Probe L I X) x ∧
      ∀ d ∈ s, W.Has P.raw (fun i ω => f d i (x i ω)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert d s _ ih =>
    rw [Finset.sup_insert, BProbe.raw_sup, World.has_sup, ih, BProbe.has_pull,
      Finset.forall_mem_insert, and_and_and_comm, and_self]

lemma pull_finset_sum_le {α : Type*} (s : Finset α) (P : BProbe L I X)
    (f : α → ∀ i, Y i →+ X i) :
    P.pull (fun i => ∑ a ∈ s, f a i) ≤ s.sup (fun a => P.pull (f a)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine (pull_congr P (g := (0 : ∀ i, Y i →+ X i)) (Eventually.of_forall fun i y => ?_)).le.trans ?_
    · simp
    · rw [pull_zero]; exact bot_le
  | @insert a s ha ih =>
    rw [Finset.sup_insert]
    have hsum : ∀ i y, (∑ b ∈ insert a s, f b i) y = f a i y + (∑ b ∈ s, f b i) y := fun i y => by
      rw [Finset.sum_insert ha]; rfl
    exact ((pull_congr P (Eventually.of_forall hsum)).le.trans (pull_add_le P _ _)).trans
      (sup_le_sup le_rfl ih)

end KerMap

/-! ## Column capacity over `D = TruncWitt p L z` (`lem:B1columns`) -/

section ColumnCapacity

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}

local instance {p : Nat.Primes} : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => by
    have h1 : ‖((p.val : OC p) : ℂ_[p])‖ = 1 := Local.isUnit_iff_norm.mp hu
    have h2 : ((p.val : OC p) : ℂ_[p]) = (p.val : ℂ_[p]) := map_natCast (OC p).subtype p.val
    rw [h2] at h1
    exact (Local.norm_p_lt_one p.val ℂ_[p]).ne h1⟩

/-- Abstract Witt-frame package satisfying the hypotheses of `lem:B1columns` (`§6.3`). -/
structure ColumnFrame (L : Series u) (I : Sector) (p : Nat.Primes) where
  X : ι → Type
  [commRing : ∀ i, CommRing (X i)]
  [finite : ∀ i, Finite (X i)]
  C : Coeff u (Ainf p) X
  F : BProbe L I X
  Lw : ℕ
  hL : 1 ≤ Lw
  z : V0 p
  hz : z ≠ 0
  R_I : ℝ
  hR : 0 ≤ R_I
  stable : F.Stable
  kill_pL : C.star ((p.val : Ainf p) ^ Lw) F = ⊥
  kill_z : C.star (WittVector.teichmuller p z) F = ⊥
  cap_F : F.cap = (Lw : ℝ) * R_I * (valDomainV0 p).val z
  one_col_bound : ∀ (y : V0 p), y ≠ 0 → ∀ (A : BProbe L I X),
    A ≤ F → C.star (p.val : Ainf p) A = ⊥ → C.star (WittVector.teichmuller p y) A = ⊥ →
      A.cap ≤ R_I * (valDomainV0 p).val y

attribute [instance] ColumnFrame.commRing ColumnFrame.finite

namespace ColumnFrame

variable {p : Nat.Primes} (CF : ColumnFrame L I p)

/-- Abbreviate the truncated Witt ring `D = TruncWitt p CF.Lw CF.z`. -/
abbrev D := TruncWitt p CF.Lw CF.z

/-- Product master probe `F_x` on `r` copies of `CF.X`. -/
def prodMaster (r : ℕ) : BProbe L I (fun i => Fin r → CF.X i) :=
  Finset.univ.sup fun j : Fin r => CF.F.pull (fun _ => Pi.evalAddMonoidHom (fun _ => CF.X _) j)

lemma has_prodMaster {r : ℕ} {W : World L} {x : W.Val (fun i => Fin r → CF.X i)} :
    W.Has (CF.prodMaster r).raw x ↔
      W.Has (Probe.tap 0 : Probe L I (fun i => Fin r → CF.X i)) x ∧
      ∀ j : Fin r, W.Has CF.F.raw (fun i ω => x i ω j) := by
  rw [prodMaster, has_finset_sup_pull]
  simp

lemma cap_prodMaster (r : ℕ) :
    (CF.prodMaster r).cap = (r : ℝ) * (CF.Lw : ℝ) * CF.R_I * (valDomainV0 p).val CF.z := by
  let P : Probe L I (fun i => Fin r → CF.X i) := Probe.pi (fun _ : Fin r => CF.F.raw)
  have hraw : (CF.prodMaster r).raw = P := by
    apply le_antisymm <;> refine Probe.le_iff.mpr fun W x hx => ?_
    · rw [CF.has_prodMaster]
      have hpi := World.has_pi.mp hx
      refine ⟨World.has_tap.mpr ⟨hx.typed, World.at_pi.mpr fun j =>
        (World.has_tap.mp ((hpi j).mono CF.F.floor)).2⟩, hpi⟩
    · rw [World.has_pi]
      exact (CF.has_prodMaster.mp hx).2
  have hcap : (CF.prodMaster r).cap = ∑ _j : Fin r, CF.F.cap := by
    apply scale_inj u I
    rw [scale_cap, hraw, Probe.len_pi, map_sum]
    simp only [scale_cap]
  rw [hcap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, CF.cap_F]
  ring

/-- Action of a column `v : Fin r → Ainf p` from `CF.X` to `Fin r → CF.X`. -/
def colAct {r : ℕ} (v : Fin r → Ainf p) (i : ι) : CF.X i →+ (Fin r → CF.X i) :=
  AddMonoidHom.pi fun j => CF.C.act (v j) i

/-- Action of an `r × m` matrix `M : Fin r → Fin m → Ainf p` from `Fin m → CF.X` to `Fin r → CF.X`. -/
def matAct {r m : ℕ} (M : Fin r → Fin m → Ainf p) (i : ι) :
    (Fin m → CF.X i) →+ (Fin r → CF.X i) :=
  AddMonoidHom.pi fun j => ∑ k : Fin m, (CF.C.act (M j k) i).comp (Pi.evalAddMonoidHom _ k)

lemma pull_colAct_prodMaster_le {r : ℕ} (v : Fin r → Ainf p) :
    (CF.prodMaster r).pull (CF.colAct v) ≤ CF.F := by
  rw [prodMaster, pull_finset_sup]
  refine Finset.sup_le fun j _ => ?_
  rw [pull_pull]
  have hcomp : ∀ i x, Pi.evalAddMonoidHom (fun _ => CF.X i) j (CF.colAct v i x) = CF.C.act (v j) i x :=
    fun _ _ => rfl
  rw [pull_congr CF.F (Eventually.of_forall hcomp)]
  exact CF.C.star_le CF.stable (v j)

lemma pull_matAct_prodMaster_le {r m : ℕ} (M : Fin r → Fin m → Ainf p) :
    (CF.prodMaster r).pull (CF.matAct M) ≤ CF.prodMaster m := by
  rw [prodMaster, pull_finset_sup]
  refine Finset.sup_le fun j _ => ?_
  rw [pull_pull]
  have hrow : ∀ i (y : Fin m → CF.X i),
      ((Pi.evalAddMonoidHom (fun _ => CF.X i) j).comp (CF.matAct M i)) y =
      (∑ k : Fin m, (CF.C.act (M j k) i).comp (Pi.evalAddMonoidHom _ k)) y :=
    fun _ _ => rfl
  refine (pull_congr CF.F (Eventually.of_forall hrow)).le.trans ?_
  refine (pull_finset_sum_le Finset.univ CF.F _).trans (Finset.sup_le fun k _ => ?_)
  rw [← pull_pull]
  exact (pull_mono _ (CF.C.star_le CF.stable (M j k))).trans
    (Finset.le_sup (f := fun k' : Fin m => CF.F.pull (fun _ => Pi.evalAddMonoidHom _ k'))
      (Finset.mem_univ k))

lemma pull_colAct_add_le {r : ℕ} (A : BProbe L I (fun i => Fin r → CF.X i)) (v w : Fin r → Ainf p) :
    A.pull (CF.colAct (v + w)) ≤ A.pull (CF.colAct v) ⊔ A.pull (CF.colAct w) := by
  refine (pull_congr A ?_).le.trans (pull_add_le A (CF.colAct v) (CF.colAct w))
  have hall : ∀ᶠ i in u, ∀ j : Fin r, CF.C.rep (v j + w j) i = CF.C.rep (v j) i + CF.C.rep (w j) i := by
    rw [Filter.eventually_all]
    exact fun j => CF.C.add (v j) (w j)
  filter_upwards [hall] with i hi x
  ext j
  change CF.C.rep (v j + w j) i * x = CF.C.rep (v j) i * x + CF.C.rep (w j) i * x
  rw [hi j, add_mul]

lemma pull_colAct_smul {r : ℕ} (A : BProbe L I (fun i => Fin r → CF.X i))
    (a : Ainf p) (v : Fin r → Ainf p) :
    A.pull (CF.colAct (fun j => a * v j)) = CF.C.star a (A.pull (CF.colAct v)) := by
  rw [Coeff.star, pull_pull]
  refine pull_congr A ?_
  have hall : ∀ᶠ i in u, ∀ j : Fin r, CF.C.rep (a * v j) i = CF.C.rep a i * CF.C.rep (v j) i := by
    rw [Filter.eventually_all]
    exact fun j => CF.C.mul a (v j)
  filter_upwards [hall] with i hi x
  ext j
  change CF.C.rep (a * v j) i * x = CF.C.rep (v j) i * (CF.C.rep a i * x)
  rw [hi j]; ring

lemma pull_colAct_zero {r : ℕ} (A : BProbe L I (fun i => Fin r → CF.X i)) :
    A.pull (CF.colAct (0 : Fin r → Ainf p)) = ⊥ := by
  refine (pull_congr A ?_).trans (pull_zero A)
  have hall : ∀ᶠ i in u, CF.C.rep 0 i = 0 := CF.C.zero
  filter_upwards [hall] with i hi x
  ext j
  change CF.C.rep 0 i * x = 0
  rw [hi, zero_mul]

/-- Any `A_inf`-column with every entry in `truncIdeal p CF.Lw CF.z` kills every `A ≤ prodMaster r`. -/
lemma pull_colAct_eq_bot_of_mem_truncIdeal {r : ℕ}
    {A : BProbe L I (fun i => Fin r → CF.X i)} (hA : A ≤ CF.prodMaster r)
    {v : Fin r → Ainf p} (hv : ∀ j, v j ∈ truncIdeal p CF.Lw CF.z) :
    A.pull (CF.colAct v) = ⊥ := by
  refine le_bot_iff.mp ((pull_mono _ hA).trans ?_)
  rw [prodMaster, pull_finset_sup]
  refine Finset.sup_le fun j _ => ?_
  rw [pull_pull]
  have hcomp : ∀ i x, Pi.evalAddMonoidHom (fun _ => CF.X i) j (CF.colAct v i x) = CF.C.act (v j) i x :=
    fun _ _ => rfl
  rw [pull_congr CF.F (Eventually.of_forall hcomp)]
  have hmem := hv j
  rw [truncIdeal, Ideal.mem_span_pair] at hmem
  obtain ⟨a₁, a₂, ha⟩ := hmem
  have h1 : CF.C.star (a₁ * (p.val : Ainf p) ^ CF.Lw) CF.F = ⊥ :=
    CF.C.kill_dvd CF.kill_pL (dvd_mul_left _ _)
  have h2 : CF.C.star (a₂ * WittVector.teichmuller p CF.z) CF.F = ⊥ :=
    CF.C.kill_dvd CF.kill_z (dvd_mul_left _ _)
  rw [← ha]
  exact (CF.C.star_add _ _ CF.F).trans (by rw [h1, h2, bot_sup_eq])

/-- Independence of `A_inf`-lifts: two lifts of the same column in `D^r` give the same pull on any
`A ≤ prodMaster r`. -/
lemma pull_colAct_congr {r : ℕ} {A : BProbe L I (fun i => Fin r → CF.X i)}
    (hA : A ≤ CF.prodMaster r) {v w : Fin r → Ainf p}
    (h : ∀ j, Ideal.Quotient.mk (truncIdeal p CF.Lw CF.z) (v j) =
      Ideal.Quotient.mk (truncIdeal p CF.Lw CF.z) (w j)) :
    A.pull (CF.colAct v) = A.pull (CF.colAct w) := by
  have aux : ∀ (v w : Fin r → Ainf p),
      (∀ j, Ideal.Quotient.mk (truncIdeal p CF.Lw CF.z) (v j) =
        Ideal.Quotient.mk (truncIdeal p CF.Lw CF.z) (w j)) →
      A.pull (CF.colAct v) ≤ A.pull (CF.colAct w) := by
    intro v w hvw
    have hdiff : A.pull (CF.colAct (v - w)) = ⊥ :=
      CF.pull_colAct_eq_bot_of_mem_truncIdeal hA fun j => Ideal.Quotient.eq.mp (hvw j)
    have hadd := CF.pull_colAct_add_le A (v - w) w
    rw [sub_add_cancel, hdiff, bot_sup_eq] at hadd
    exact hadd
  exact le_antisymm (aux v w h) (aux w v fun j => (h j).symm)

/-- Choose a lift of a column `w : Fin r → CF.D` to `Fin r → Ainf p`. -/
def liftCol {r : ℕ} (w : Fin r → CF.D) : Fin r → Ainf p :=
  fun j => (Ideal.Quotient.mk_surjective (w j)).choose

lemma mk_liftCol {r : ℕ} (w : Fin r → CF.D) (j : Fin r) :
    Ideal.Quotient.mk (truncIdeal p CF.Lw CF.z) (CF.liftCol w j) = w j :=
  (Ideal.Quotient.mk_surjective (w j)).choose_spec

/-- The correction kernel `K_U` of a finitely generated submodule `U ≤ D^r` (`lem:B1columns`). -/
def K_submod {r : ℕ} (U : Submodule CF.D (Fin r → CF.D)) (hU : U.FG) :
    BProbe L I (fun i => Fin r → CF.X i) :=
  let S := hU.choose
  let e := Fintype.equivFin S
  kerFamily (fun k => CF.colAct (CF.liftCol (e.symm k).1)) (CF.prodMaster r)

/-- Universal property & complete independence of generators/lifts for `K_submod` (`lem:B1columns`). -/
theorem le_K_submod {r : ℕ} {U : Submodule CF.D (Fin r → CF.D)} (hU : U.FG)
    {A : BProbe L I (fun i => Fin r → CF.X i)} :
    A ≤ CF.K_submod U hU ↔
      A ≤ CF.prodMaster r ∧
      ∀ w ∈ U, ∀ v : Fin r → Ainf p,
        (∀ j, Ideal.Quotient.mk (truncIdeal p CF.Lw CF.z) (v j) = w j) →
        A.pull (CF.colAct v) = ⊥ := by
  unfold K_submod
  rw [le_kerFamily]
  let S := hU.choose
  have hS : Submodule.span CF.D (S : Set (Fin r → CF.D)) = U := hU.choose_spec
  let e := Fintype.equivFin S
  constructor
  · rintro ⟨hA, hkill⟩
    refine ⟨hA, fun w hw v hv => ?_⟩
    -- First show `A.pull (colAct (liftCol w)) = ⊥` by span induction on `w ∈ U = span S`.
    have hkill_lift : ∀ u ∈ U, A.pull (CF.colAct (CF.liftCol u)) = ⊥ := by
      intro u hu
      rw [← hS] at hu
      refine Submodule.span_induction (p := fun u _ => A.pull (CF.colAct (CF.liftCol u)) = ⊥)
        ?_ ?_ ?_ ?_ hu
      · intro s hs
        have h := hkill (e ⟨s, hs⟩)
        simpa [S, e, Equiv.symm_apply_apply] using h
      · rw [CF.pull_colAct_congr hA (w := 0) (fun j => by rw [CF.mk_liftCol]; simp),
          CF.pull_colAct_zero]
      · intro u₁ u₂ _ _ h1 h2
        rw [CF.pull_colAct_congr hA (w := CF.liftCol u₁ + CF.liftCol u₂)
          (fun j => by rw [CF.mk_liftCol]; change _ = Ideal.Quotient.mk _ (CF.liftCol u₁ j + CF.liftCol u₂ j)
                       rw [map_add, CF.mk_liftCol, CF.mk_liftCol]; rfl)]
        exact le_bot_iff.mp ((CF.pull_colAct_add_le A _ _).trans (by rw [h1, h2, bot_sup_eq]))
      · intro c u₁ _ h1
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        rw [CF.pull_colAct_congr hA (w := fun j => a * CF.liftCol u₁ j)
          (fun j => by rw [CF.mk_liftCol, map_mul, CF.mk_liftCol]; rfl)]
        rw [CF.pull_colAct_smul, h1, Coeff.star_bot]
    rw [CF.pull_colAct_congr hA (w := CF.liftCol w) (fun j => by rw [hv j, CF.mk_liftCol])]
    exact hkill_lift w hw
  · rintro ⟨hA, hkill⟩
    refine ⟨hA, fun k => hkill (e.symm k).1 (hS ▸ Submodule.subset_span (e.symm k).2)
      (CF.liftCol (e.symm k).1) (CF.mk_liftCol _)⟩

lemma K_submod_le {r : ℕ} (U : Submodule CF.D (Fin r → CF.D)) (hU : U.FG) :
    CF.K_submod U hU ≤ CF.prodMaster r :=
  ((CF.le_K_submod hU).mp le_rfl).1

lemma K_submod_antitone {r : ℕ} {U V : Submodule CF.D (Fin r → CF.D)}
    (hU : U.FG) (hV : V.FG) (hUV : U ≤ V) :
    CF.K_submod V hV ≤ CF.K_submod U hU := by
  rw [CF.le_K_submod hU]
  have h := (CF.le_K_submod hV).mp le_rfl
  exact ⟨h.1, fun w hw v hv => h.2 w (hUV hw) v hv⟩

lemma K_submod_bot {r : ℕ} : CF.K_submod (⊥ : Submodule CF.D (Fin r → CF.D)) Submodule.fg_bot = CF.prodMaster r := by
  refine le_antisymm (CF.K_submod_le _ _) ((CF.le_K_submod _).mpr ⟨le_rfl, fun w hw v hv => ?_⟩)
  have hw0 : w = 0 := (Submodule.mem_bot _).mp hw
  subst hw0
  exact CF.pull_colAct_eq_bot_of_mem_truncIdeal le_rfl fun j =>
    Ideal.Quotient.eq_zero_iff_mem.mp (hv j)

lemma K_submod_top {r : ℕ} (htop : (⊤ : Submodule CF.D (Fin r → CF.D)).FG) :
    CF.K_submod (⊤ : Submodule CF.D (Fin r → CF.D)) htop = ⊥ := by
  refine le_bot_iff.mp ?_
  have h := (CF.le_K_submod htop).mp le_rfl
  -- Every standard basis vector `Pi.single j 1` kills `K_submod ⊤`, hence `sumHom` kills `K_submod ⊤`.
  have hbasis : ∀ j : Fin r, (CF.K_submod ⊤ htop).pull (CF.colAct (Pi.single j (1 : Ainf p))) = ⊥ := by
    intro j
    refine h.2 (Pi.single j (1 : CF.D)) trivial (Pi.single j (1 : Ainf p)) fun k => ?_
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  -- `sumHom (fun j => colAct (Pi.single j 1))` is eventually the identity on `Fin r → CF.X i`!
  have hsum_bot : (CF.K_submod ⊤ htop).pull (sumHom fun j : Fin r => CF.colAct (Pi.single j (1 : Ainf p))) = ⊥ :=
    (pull_sumHom_eq_bot_iff _ _).mpr hbasis
  have hid : ∀ᶠ i in u, ∀ x : Fin r → CF.X i,
      sumHom (fun j : Fin r => CF.colAct (Pi.single j (1 : Ainf p))) i x = x := by
    filter_upwards [CF.C.one, CF.C.zero] with i h1 h0 x
    ext k
    simp only [sumHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply, colAct,
      AddMonoidHom.pi_apply, Coeff.act_apply]
    rw [Finset.sum_eq_single k]
    · simp [h1]
    · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk), h0]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [← pull_id (CF.K_submod ⊤ htop), pull_congr _ (hid.mono fun i hi x => (hi x).symm)]
  exact hsum_bot.le

/-- **`lem:B1columns` (sum → meet)**: `K_{U ⊔ U'} = K_U ⊓ K_{U'}`. -/
theorem K_submod_sup {r : ℕ} {U V : Submodule CF.D (Fin r → CF.D)}
    (hU : U.FG) (hV : V.FG) :
    CF.K_submod (U ⊔ V) (hU.sup hV) = CF.K_submod U hU ⊓ CF.K_submod V hV := by
  refine le_antisymm (le_inf (CF.K_submod_antitone hU (hU.sup hV) le_sup_left)
    (CF.K_submod_antitone hV (hU.sup hV) le_sup_right)) ?_
  rw [CF.le_K_submod (hU.sup hV)]
  refine ⟨inf_le_left.trans (CF.K_submod_le U hU), fun w hw v hv => ?_⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hw
  have h1 : (CF.K_submod U hU ⊓ CF.K_submod V hV).pull (CF.colAct (CF.liftCol u₁)) = ⊥ :=
    le_bot_iff.mp ((pull_mono _ inf_le_left).trans_eq
      (((CF.le_K_submod hU).mp le_rfl).2 u₁ hu₁ _ (CF.mk_liftCol u₁)))
  have h2 : (CF.K_submod U hU ⊓ CF.K_submod V hV).pull (CF.colAct (CF.liftCol u₂)) = ⊥ :=
    le_bot_iff.mp ((pull_mono _ inf_le_right).trans_eq
      (((CF.le_K_submod hV).mp le_rfl).2 u₂ hu₂ _ (CF.mk_liftCol u₂)))
  rw [CF.pull_colAct_congr (inf_le_left.trans (CF.K_submod_le U hU))
    (w := CF.liftCol u₁ + CF.liftCol u₂)
    (fun j => by rw [hv j]; change _ = Ideal.Quotient.mk _ (CF.liftCol u₁ j + CF.liftCol u₂ j)
                 rw [map_add, CF.mk_liftCol, CF.mk_liftCol]; rfl)]
  exact le_bot_iff.mp ((CF.pull_colAct_add_le _ _ _).trans (by rw [h1, h2, bot_sup_eq]))

/-- Single-generator step: `K_{U ⊔ D w} = kerMap (colAct v) (K_U)` for any lift `v` of `w`. -/
lemma K_submod_step {r : ℕ} {U : Submodule CF.D (Fin r → CF.D)} (hU : U.FG)
    (w : Fin r → CF.D) (v : Fin r → Ainf p)
    (hv : ∀ j, Ideal.Quotient.mk (truncIdeal p CF.Lw CF.z) (v j) = w j) :
    CF.K_submod (U ⊔ Submodule.span CF.D {w}) (hU.sup (Submodule.fg_span_singleton w)) =
      kerMap (CF.colAct v) (CF.K_submod U hU) := by
  have hUw : (U ⊔ Submodule.span CF.D {w}).FG := hU.sup (Submodule.fg_span_singleton w)
  refine le_antisymm ?_ ?_
  · rw [le_kerMap]
    refine ⟨CF.K_submod_antitone hU hUw le_sup_left,
      ((CF.le_K_submod hUw).mp le_rfl).2 w (Submodule.mem_sup_right (Submodule.subset_span rfl)) v hv⟩
  · rw [CF.le_K_submod hUw]
    have hK := (CF.le_K_submod hU).mp le_rfl
    have hle : kerMap (CF.colAct v) (CF.K_submod U hU) ≤ CF.prodMaster r :=
      (kerMap_le _ _).trans hK.1
    refine ⟨hle, fun y hy v' hv' => ?_⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    have h1 : (kerMap (CF.colAct v) (CF.K_submod U hU)).pull (CF.colAct (CF.liftCol u₁)) = ⊥ :=
      le_bot_iff.mp ((pull_mono _ (kerMap_le _ _)).trans_eq (hK.2 u₁ hu₁ _ (CF.mk_liftCol u₁)))
    have h2 : (kerMap (CF.colAct v) (CF.K_submod U hU)).pull (CF.colAct (fun j => a * v j)) = ⊥ := by
      rw [CF.pull_colAct_smul, pull_kerMap, Coeff.star_bot]
    rw [CF.pull_colAct_congr hle (w := CF.liftCol u₁ + fun j => a * v j) (fun j => by
      rw [hv' j]
      change _ = Ideal.Quotient.mk _ (CF.liftCol u₁ j + a * v j)
      rw [map_add, map_mul, CF.mk_liftCol, hv j]; rfl)]
    exact le_bot_iff.mp ((CF.pull_colAct_add_le _ _ _).trans (by rw [h1, h2, bot_sup_eq]))

/-- Capacity drop along a single cyclic step `U ⊔ D w` with `p • w ∈ U` and `[d] • w ∈ U` is at most
`R_I * val d`. -/
lemma cap_K_submod_step_le {r : ℕ} {U : Submodule CF.D (Fin r → CF.D)} (hU : U.FG)
    (w : Fin r → CF.D) (d : V0 p) (hd : d ≠ 0)
    (hpw : (p.val : CF.D) • w ∈ U)
    (hdw : Ideal.Quotient.mk (truncIdeal p CF.Lw CF.z) (WittVector.teichmuller p d) • w ∈ U) :
    (CF.K_submod U hU).cap -
      (CF.K_submod (U ⊔ Submodule.span CF.D {w}) (hU.sup (Submodule.fg_span_singleton w))).cap ≤
      CF.R_I * (valDomainV0 p).val d := by
  let v := CF.liftCol w
  rw [CF.K_submod_step hU w v (CF.mk_liftCol w), cap_kerMap, sub_sub_cancel]
  have hKU := (CF.le_K_submod hU).mp le_rfl
  refine CF.one_col_bound d hd ((CF.K_submod U hU).pull (CF.colAct v))
    ((pull_mono _ hKU.1).trans (CF.pull_colAct_prodMaster_le v)) ?_ ?_
  · rw [← CF.pull_colAct_smul]
    exact hKU.2 ((p.val : CF.D) • w) hpw (fun j => (p.val : Ainf p) * v j) fun j => by
      rw [map_mul, map_natCast, CF.mk_liftCol]; rfl
  · rw [← CF.pull_colAct_smul]
    exact hKU.2 _ hdw (fun j => WittVector.teichmuller p d * v j) fun j => by
      rw [map_mul, CF.mk_liftCol]; rfl

private lemma fg_comap_subtype {r : ℕ}
    {A B : Submodule CF.D (Fin r → CF.D)} (hBA : B ≤ A) (hB : B.FG) :
    (B.comap A.subtype).FG := by
  obtain ⟨S, hS⟩ := hB
  have hmemA : ∀ s : S, s.1 ∈ A := fun s => hBA (by rw [← hS]; exact Submodule.subset_span s.2)
  refine ⟨S.attach.image fun s => ⟨s.1, hmemA s⟩, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]; intro x hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    change s.1 ∈ B; rw [← hS]; exact Submodule.subset_span s.2
  · intro x hx
    have hxS : x.1 ∈ Submodule.span CF.D (S : Set _) := by rw [hS]; exact hx
    rw [Finsupp.mem_span_iff_linearCombination] at hxS
    obtain ⟨l, hl⟩ := hxS
    rw [Finsupp.linearCombination_apply] at hl
    have hxeq : x = ∑ s ∈ l.support, l s • (⟨s.1, hmemA s⟩ : A) := by
      apply Subtype.ext
      simpa [Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hl.symm
    rw [hxeq]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_image.mpr ⟨s, Finset.mem_attach _ s, rfl⟩))

/-- Telescoping bound along any cyclic filtration of a quotient `A / B` in `D^r`. -/
private lemma cap_diff_le_wlen_quot {r : ℕ}
    {A B : Submodule CF.D (Fin r → CF.D)} (hBA : B ≤ A) (hA : A.FG) (hB : B.FG) :
    (CF.K_submod B hB).cap - (CF.K_submod A hA).cap ≤
      CF.R_I * wlen CF.hz CF.hL
        (isFP_quot_of_fg ((isCoherent_of_isFP (isCoherent_truncWitt p CF.hz CF.Lw)
          (isFP_free CF.D r)).2 A hA) (CF.fg_comap_subtype hBA hB)) := by
  let B' := B.comap A.subtype
  have hB' : B'.FG := CF.fg_comap_subtype hBA hB
  have hFPQ := isFP_quot_of_fg ((isCoherent_of_isFP (isCoherent_truncWitt p CF.hz CF.Lw)
    (isFP_free CF.D r)).2 A hA) hB'
  obtain ⟨N, V, wQ, d, hV0, hVtop, hVstep, hVp, hdne, hVd, hsum⟩ :=
    wlen_cyclic_filtration CF.hz CF.hL hFPQ
  -- Lift each `wQ i : A ⧸ B'` to `w i : Fin r → CF.D` in `A`.
  choose a ha using fun i : Fin N => Submodule.mkQ_surjective B' (wQ i)
  let w (i : Fin N) : Fin r → CF.D := (a i).1
  -- Lift filtration `U j := (V j).comap B'.mkQ |>.map A.subtype` in `D^r`.
  let U (j : Fin (N + 1)) : Submodule CF.D (Fin r → CF.D) :=
    ((V j).comap B'.mkQ).map A.subtype
  have hU0 : U 0 = B := by
    ext x
    simp only [U, hV0, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.mem_bot]
    constructor
    · rintro ⟨⟨y, hy⟩, hmk, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero B').mp hmk
    · intro hx
      exact ⟨⟨x, hBA hx⟩, (Submodule.Quotient.mk_eq_zero B').mpr hx, rfl⟩
  have hUtop : U (Fin.last N) = A := by
    ext x
    simp only [U, hVtop, Submodule.comap_top, Submodule.mem_map, Submodule.mem_top,
      Submodule.coe_subtype, true_and]
    exact ⟨fun ⟨⟨y, hy⟩, h⟩ => h ▸ hy, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hUstep : ∀ i : Fin N, U i.succ = U i.castSucc ⊔ Submodule.span CF.D {w i} := by
    intro i; ext x
    simp only [U, hVstep i, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.mem_sup, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨⟨y, hy⟩, hmem, rfl⟩
      obtain ⟨q₁, hq₁, q₂, ⟨c, rfl⟩, hadd⟩ := hmem
      have hsub : B'.mkQ (⟨y, hy⟩ - c • a i) = q₁ := by
        rw [map_sub, map_smul, ha i, ← hadd]; abel
      refine ⟨y - c • w i, ⟨⟨y, hy⟩ - c • a i, by rwa [hsub], rfl⟩, c • w i, ⟨c, rfl⟩, ?_⟩
      abel
    · rintro ⟨u₁, ⟨b₁, hq₁, rfl⟩, _, ⟨c, rfl⟩, rfl⟩
      refine ⟨b₁ + c • a i, ?_, rfl⟩
      have hq : B'.mkQ (b₁ + c • a i) = B'.mkQ b₁ + c • wQ i :=
        (B'.mkQ.map_add b₁ (c • a i)).trans
          (congrArg (B'.mkQ b₁ + ·) ((B'.mkQ.map_smul c (a i)).trans (congrArg (c • ·) (ha i))))
      exact ⟨B'.mkQ b₁, hq₁, c • wQ i, ⟨c, rfl⟩, hq.symm⟩
  have hUfg : ∀ j : Fin (N + 1), (U j).FG := by
    intro ⟨j, hj⟩
    induction j with
    | zero => simpa [hU0] using hB
    | succ j ih =>
      have hst := hUstep ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      change (U (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin N).succ).FG
      rw [hst]
      exact (ih (Nat.lt_of_succ_lt hj)).sup (Submodule.fg_span_singleton _)
  -- Telescoping sum over `j = 0 .. N - 1`.
  have htel : ∀ (k : ℕ) (hk : k ≤ N),
      (CF.K_submod B hB).cap - (CF.K_submod (U ⟨k, Nat.lt_succ_of_le hk⟩) (hUfg _)).cap ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k), CF.R_I * (valDomainV0 p).val (d i) := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : CF.K_submod B hB = CF.K_submod (U 0) (hUfg 0) :=
        le_antisymm (CF.K_submod_antitone (hUfg 0) hB hU0.le) (CF.K_submod_antitone hB (hUfg 0) hU0.ge)
      simp [heq]
    | succ k ih =>
      intro hk
      let idx : Fin N := ⟨k, hk⟩
      have hst : U ⟨k + 1, Nat.lt_succ_of_le hk⟩ = U idx.castSucc ⊔ Submodule.span CF.D {w idx} :=
        hUstep idx
      have hpw : (p.val : CF.D) • w idx ∈ U idx.castSucc := by
        refine ⟨(p.val : CF.D) • a idx, ?_, rfl⟩
        change B'.mkQ ((p.val : CF.D) • a idx) ∈ V idx.castSucc
        rw [LinearMap.map_smul, ha idx]
        exact hVp idx
      have hdw : Ideal.Quotient.mk (truncIdeal p CF.Lw CF.z) (WittVector.teichmuller p (d idx)) • w idx ∈
          U idx.castSucc := by
        refine ⟨Ideal.Quotient.mk (truncIdeal p CF.Lw CF.z) (WittVector.teichmuller p (d idx)) • a idx, ?_, rfl⟩
        change B'.mkQ (Ideal.Quotient.mk (truncIdeal p CF.Lw CF.z) (WittVector.teichmuller p (d idx)) • a idx) ∈
          V idx.castSucc
        rw [LinearMap.map_smul, ha idx]
        exact hVd idx
      have hstep := CF.cap_K_submod_step_le (hUfg idx.castSucc) (w idx) (d idx) (hdne idx) hpw hdw
      have hcongr : CF.K_submod (U ⟨k + 1, Nat.lt_succ_of_le hk⟩) (hUfg _) =
          CF.K_submod (U idx.castSucc ⊔ Submodule.span CF.D {w idx})
            ((hUfg idx.castSucc).sup (Submodule.fg_span_singleton (w idx))) :=
        le_antisymm (CF.K_submod_antitone _ _ hst.ge) (CF.K_submod_antitone _ _ hst.le)
      rw [hcongr]
      have hfilt : Finset.univ.filter (fun i : Fin N => i.1 < k + 1) =
          insert idx (Finset.univ.filter (fun i : Fin N => i.1 < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]
        omega
      rw [hfilt, Finset.sum_insert (by simp [idx])]
      have hih : (CF.K_submod B hB).cap - (CF.K_submod (U idx.castSucc) (hUfg idx.castSucc)).cap ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k), CF.R_I * (valDomainV0 p).val (d i) :=
        ih (Nat.le_of_succ_le hk)
      linarith
  have hfinal := htel N le_rfl
  have hfilt : Finset.univ.filter (fun i : Fin N => i.1 < N) = Finset.univ := by ext i; simp
  have hcongrTop : CF.K_submod (U ⟨N, Nat.lt_succ_self N⟩) (hUfg _) = CF.K_submod A hA :=
    le_antisymm (CF.K_submod_antitone hA (hUfg _) hUtop.ge) (CF.K_submod_antitone (hUfg _) hA hUtop.le)
  rw [hfilt, hcongrTop, ← Finset.mul_sum, ← hsum] at hfinal
  exact hfinal

/-- **`lem:B1columns` (Equation `eq:B1columns`)**: for every finitely generated submodule `U ≤ D^r`,
`cap K_U = R_I * wlen (D^r ⧸ U)`. -/
theorem cap_K_submod {r : ℕ} (U : Submodule CF.D (Fin r → CF.D)) (hU : U.FG) :
    (CF.K_submod U hU).cap =
      CF.R_I * wlen CF.hz CF.hL (isFP_quot_of_fg (isFP_free CF.D r) hU) := by
  have htop_fg : (⊤ : Submodule CF.D (Fin r → CF.D)).FG :=
    (isCoherent_of_isFP (isCoherent_truncWitt p CF.hz CF.Lw) (isFP_free CF.D r)).1.fg_top
  -- Bound 1: `cap K_⊥ - cap K_U ≤ R_I * wlen (U / ⊥) = R_I * wlen U`.
  have h1 := CF.cap_diff_le_wlen_quot (A := U) (B := ⊥) bot_le hU Submodule.fg_bot
  -- Bound 2: `cap K_U - cap K_⊤ ≤ R_I * wlen (⊤ / U) = R_I * wlen (D^r / U)`.
  have h2 := CF.cap_diff_le_wlen_quot (A := ⊤) (B := U) le_top htop_fg hU
  -- Identify `U ⧸ (⊥.comap U.subtype) ≃ U` and `⊤ ⧸ (U.comap ⊤.subtype) ≃ (D^r ⧸ U)`.
  have heq1 : wlen CF.hz CF.hL (isFP_quot_of_fg
      ((isCoherent_of_isFP (isCoherent_truncWitt p CF.hz CF.Lw) (isFP_free CF.D r)).2 U hU)
      (CF.fg_comap_subtype bot_le Submodule.fg_bot)) =
      wlen CF.hz CF.hL ((isCoherent_of_isFP (isCoherent_truncWitt p CF.hz CF.Lw) (isFP_free CF.D r)).2 U hU) := by
    let e1 : (U ⧸ (⊥ : Submodule CF.D (Fin r → CF.D)).comap U.subtype) ≃ₗ[CF.D] U :=
      (Submodule.quotEquivOfEqBot _ (by ext ⟨x, hx⟩; simp [Subtype.ext_iff]))
    exact wlen_congr CF.hz CF.hL _ _ e1
  have heq2 : wlen CF.hz CF.hL (isFP_quot_of_fg
      ((isCoherent_of_isFP (isCoherent_truncWitt p CF.hz CF.Lw) (isFP_free CF.D r)).2 ⊤ htop_fg)
      (CF.fg_comap_subtype le_top hU)) =
      wlen CF.hz CF.hL (isFP_quot_of_fg (isFP_free CF.D r) hU) := by
    let e2 : ((⊤ : Submodule CF.D (Fin r → CF.D)) ⧸ U.comap (⊤ : Submodule CF.D (Fin r → CF.D)).subtype) ≃ₗ[CF.D]
        ((Fin r → CF.D) ⧸ U) :=
      Submodule.Quotient.equiv _ _ Submodule.topEquiv (by ext x; simp)
    exact wlen_congr CF.hz CF.hL _ _ e2
  rw [heq1, CF.K_submod_bot, CF.cap_prodMaster] at h1
  rw [heq2, CF.K_submod_top, cap_bot, sub_zero] at h2
  -- Total sum identity: `wlen U + wlen (D^r / U) = wlen (D^r) = r * Lw * val z`!
  have htot := wlen_quot_add_sub CF.hz CF.hL (isFP_free CF.D r) U hU
  rw [wlen_free_fin CF.hz CF.hL r] at htot
  have hsum_eq : CF.R_I * wlen CF.hz CF.hL ((isCoherent_of_isFP (isCoherent_truncWitt p CF.hz CF.Lw)
      (isFP_free CF.D r)).2 U hU) +
      CF.R_I * wlen CF.hz CF.hL (isFP_quot_of_fg (isFP_free CF.D r) hU) =
      (r : ℝ) * (CF.Lw : ℝ) * CF.R_I * (valDomainV0 p).val CF.z := by
    rw [← mul_add, ← htot]; ring
  linarith

/-- **`lem:B1columns` (intersection → join)**: `K_{U ⊓ V} = K_U ⊔ K_V`. -/
theorem K_submod_inf {r : ℕ} {U V : Submodule CF.D (Fin r → CF.D)}
    (hU : U.FG) (hV : V.FG) :
    CF.K_submod (U ⊓ V) (fg_inf_of_coherent (isCoherent_truncWitt p CF.hz CF.Lw)
      (isFP_free CF.D r) hU hV) = CF.K_submod U hU ⊔ CF.K_submod V hV := by
  have hUV_inf := fg_inf_of_coherent (isCoherent_truncWitt p CF.hz CF.Lw) (isFP_free CF.D r) hU hV
  have hle : CF.K_submod U hU ⊔ CF.K_submod V hV ≤ CF.K_submod (U ⊓ V) hUV_inf :=
    sup_le (CF.K_submod_antitone hUV_inf hU inf_le_left) (CF.K_submod_antitone hUV_inf hV inf_le_right)
  refine (eq_of_cap_le hle ?_).symm
  -- Modularity: `(K_U ⊔ K_V).cap + (K_U ⊓ K_V).cap = K_U.cap + K_V.cap`.
  have hmod := cap_modular (CF.K_submod U hU) (CF.K_submod V hV)
  rw [← CF.K_submod_sup hU hV] at hmod
  rw [CF.cap_K_submod U hU, CF.cap_K_submod V hV,
    CF.cap_K_submod (U ⊔ V) (hU.sup hV)] at hmod
  rw [CF.cap_K_submod (U ⊓ V) hUV_inf]
  -- Show `wlen (D^r / (U ⊓ V)) + wlen (D^r / (U ⊔ V)) = wlen (D^r / U) + wlen (D^r / V)`
  -- via `0 → U / (U ⊓ V) → D^r / (U ⊓ V) → D^r / U → 0` and `(U ⊔ V) / V ≃ U / (U ⊓ V)`!
  have hcoh := isCoherent_of_isFP (isCoherent_truncWitt p CF.hz CF.Lw) (isFP_free CF.D r)
  have h1 := wlen_quot_add_sub CF.hz CF.hL (isFP_free CF.D r) U hU
  have h2 := wlen_quot_add_sub CF.hz CF.hL (isFP_free CF.D r) V hV
  have h3 := wlen_quot_add_sub CF.hz CF.hL (isFP_free CF.D r) (U ⊔ V) (hU.sup hV)
  have h4 := wlen_quot_add_sub CF.hz CF.hL (isFP_free CF.D r) (U ⊓ V) hUV_inf
  -- SES `0 → (U ⊓ V) → U × V → (U ⊔ V) → 0` (`x ↦ (x, -x)` and `(a, b) ↦ a + b`)!
  let ι : (U ⊓ V : Submodule CF.D (Fin r → CF.D)) →ₗ[CF.D] (U × V) :=
    { toFun := fun x => (⟨x.1, x.2.1⟩, ⟨-x.1, V.neg_mem x.2.2⟩)
      map_add' := fun a b => Prod.ext (Subtype.ext rfl) (Subtype.ext (neg_add a.1 b.1))
      map_smul' := fun c a => Prod.ext (Subtype.ext rfl) (Subtype.ext (smul_neg c a.1).symm) }
  let π : (U × V) →ₗ[CF.D] (U ⊔ V : Submodule CF.D (Fin r → CF.D)) :=
    { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem _ (Submodule.mem_sup_left p.1.2)
        (Submodule.mem_sup_right p.2.2)⟩
      map_add' := fun a b => Subtype.ext (by
        change (a.1.1 + b.1.1) + (a.2.1 + b.2.1) = (a.1.1 + a.2.1) + (b.1.1 + b.2.1); abel)
      map_smul' := fun c a => Subtype.ext (by change c • a.1.1 + c • a.2.1 = c • (a.1.1 + a.2.1); rw [smul_add]) }
  have hinj : Function.Injective ι := fun a b hab =>
    Subtype.ext (congrArg (fun p : U × V => p.1.1) hab)
  have hsurj : Function.Surjective π := by
    rintro ⟨x, hx⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  have hex : LinearMap.range ι = LinearMap.ker π := by
    ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨x, hx⟩, h⟩
      have h1 : x = a := congrArg (fun p : U × V => p.1.1) h
      have h2 : -x = b := congrArg (fun p : U × V => p.2.1) h
      exact Subtype.ext (by change a + b = 0; rw [← h1, ← h2, add_neg_cancel])
    · intro h
      have hab : a + b = 0 := congrArg Subtype.val h
      have hba : -a = b := eq_of_sub_eq_zero (by linear_combination -hab)
      have haV : a ∈ V := by rw [show a = -b by linear_combination -hba]; exact V.neg_mem hb
      refine ⟨⟨a, ha, haV⟩, Prod.ext (Subtype.ext rfl) (Subtype.ext hba)⟩
  have hses := wlen_add_of_exact CF.hz CF.hL (hcoh.2 (U ⊓ V) hUV_inf)
    (isFP_prod (hcoh.2 U hU) (hcoh.2 V hV)) (hcoh.2 (U ⊔ V) (hU.sup hV)) ι π hinj hsurj hex
  rw [wlen_prod CF.hz CF.hL (hcoh.2 U hU) (hcoh.2 V hV)] at hses
  have hmod_w : wlen CF.hz CF.hL (isFP_quot_of_fg (isFP_free CF.D r) hUV_inf) +
      wlen CF.hz CF.hL (isFP_quot_of_fg (isFP_free CF.D r) (hU.sup hV)) =
      wlen CF.hz CF.hL (isFP_quot_of_fg (isFP_free CF.D r) hU) +
      wlen CF.hz CF.hL (isFP_quot_of_fg (isFP_free CF.D r) hV) := by linarith
  have hmul := congrArg (CF.R_I * ·) hmod_w
  linarith

/-- Reduction of an `r × m` matrix `M` over `Ainf p` to a `D`-linear map `D^m →ₗ[D] D^r`. -/
def matBar {r m : ℕ} (M : Fin r → Fin m → Ainf p) : (Fin m → CF.D) →ₗ[CF.D] (Fin r → CF.D) where
  toFun y j := ∑ k : Fin m, Ideal.Quotient.mk (truncIdeal p CF.Lw CF.z) (M j k) * y k
  map_add' y₁ y₂ := funext fun j => by
    change (∑ k, _ * (y₁ k + y₂ k)) = (∑ k, _) + (∑ k, _)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => mul_add _ _ _
  map_smul' c y := funext fun j => by
    change (∑ k, _ * (c * y k)) = c * (∑ k, _)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- **`lem:B1columns` (pull by a matrix)**: for any `r × m` matrix `M` over `Ainf p` with reduction
`Mbar : (Fin m → D) →ₗ[D] (Fin r → D)`, `(K_U).pull (matAct M) = K_{Mbar⁻¹(U)}`. -/
theorem K_submod_pull {r m : ℕ} (U : Submodule CF.D (Fin r → CF.D)) (hU : U.FG)
    (M : Fin r → Fin m → Ainf p) :
    let Mbar := CF.matBar M
    have hpre : (U.comap Mbar).FG := by
      have hcoh := isCoherent_truncWitt p CF.hz CF.Lw
      have hQ := isFP_quot_of_fg (isFP_free CF.D r) hU
      have hker : U.comap Mbar = LinearMap.ker (U.mkQ.comp Mbar) := by
        ext y; simp [Submodule.mem_comap, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]
      rw [hker]
      -- Image of `U.mkQ.comp Mbar` is a finitely generated submodule of `D^r / U`, hence `IsFP` by coherence!
      have him_fg : (LinearMap.range (U.mkQ.comp Mbar)).FG := by
        have htop_fg := (isCoherent_of_isFP hcoh (isFP_free CF.D m)).1.fg_top
        rw [← Submodule.map_top]
        exact htop_fg.map _
      have him_fp := (isCoherent_of_isFP hcoh hQ).2 _ him_fg
      let φ : (Fin m → CF.D) →ₗ[CF.D] LinearMap.range (U.mkQ.comp Mbar) :=
        (U.mkQ.comp Mbar).rangeRestrict
      have hker_eq : LinearMap.ker (U.mkQ.comp Mbar) = LinearMap.ker φ := by
        ext y; simp [φ, LinearMap.mem_ker]
      rw [hker_eq]
      exact isFP_ker_fg_of_surj him_fp φ (fun ⟨_, y, hy⟩ => ⟨y, Subtype.ext hy⟩)
    (CF.K_submod U hU).pull (CF.matAct M) = CF.K_submod (U.comap Mbar) hpre := by
  intro Mbar hpre
  -- Step 1: `(K_U).pull (matAct M) ≤ K_{Mbar⁻¹(U)}`.
  have hle : (CF.K_submod U hU).pull (CF.matAct M) ≤ CF.K_submod (U.comap Mbar) hpre := by
    rw [CF.le_K_submod hpre]
    have hKU := (CF.le_K_submod hU).mp le_rfl
    refine ⟨(pull_mono _ hKU.1).trans (CF.pull_matAct_prodMaster_le M), fun w hw v hv => ?_⟩
    rw [pull_pull]
    -- `matAct M ∘ colAct v` equals `colAct (M *ᵥ v)`!
    let Mv : Fin r → Ainf p := fun j => ∑ k : Fin m, M j k * v k
    have hcomp : ∀ᶠ i in u, ∀ x : CF.X i,
        CF.matAct M i (CF.colAct v i x) = CF.colAct Mv i x := by
      have hall : ∀ᶠ i in u, ∀ j : Fin r,
          CF.C.rep (Mv j) i = ∑ k : Fin m, CF.C.rep (M j k) i * CF.C.rep (v k) i := by
        rw [Filter.eventually_all]
        intro j
        have hmul : ∀ k : Fin m, ∀ᶠ i in u, CF.C.rep (M j k * v k) i = CF.C.rep (M j k) i * CF.C.rep (v k) i :=
          fun k => CF.C.mul (M j k) (v k)
        have hsum : ∀ (s : Finset (Fin m)), ∀ᶠ i in u,
            CF.C.rep (∑ k ∈ s, M j k * v k) i = ∑ k ∈ s, CF.C.rep (M j k * v k) i := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using CF.C.zero
          | @insert a s ha ih =>
            filter_upwards [CF.C.add (M j a * v a) (∑ k ∈ s, M j k * v k), ih] with i h1 h2
            rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, h2]
        filter_upwards [hsum Finset.univ, Filter.eventually_all.mpr hmul] with i hs hm
        rw [hs]
        exact Finset.sum_congr rfl fun k _ => hm k
      filter_upwards [hall] with i hi x
      ext j
      simp only [matAct, colAct, AddMonoidHom.pi_apply, AddMonoidHom.coe_finsetSum,
        Finset.sum_apply, AddMonoidHom.coe_comp, Function.comp_apply, Pi.evalAddMonoidHom_apply,
        Coeff.act_apply, hi j, Finset.sum_mul, mul_assoc]
    rw [pull_congr (CF.K_submod U hU) hcomp]
    refine hKU.2 (Mbar w) hw Mv fun j => ?_
    simp only [Mv, Mbar, matBar, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [hv k]
  -- Step 2: Capacities agree via `eq:B1kill`: `cap ((K_U).pull (matAct M)) = cap K_U - cap K_{U ⊔ im Mbar}`!
  refine eq_of_cap_le hle ?_
  have him_fg : (LinearMap.range Mbar).FG := by
    have htop_fg := (isCoherent_of_isFP (isCoherent_truncWitt p CF.hz CF.Lw) (isFP_free CF.D m)).1.fg_top
    rw [← Submodule.map_top]
    exact htop_fg.map Mbar
  -- Identify `kerMap (matAct M) (K_U) = K_{U ⊔ range Mbar}`!
  have hker_eq : kerMap (CF.matAct M) (CF.K_submod U hU) =
      CF.K_submod (U ⊔ LinearMap.range Mbar) (hU.sup him_fg) := by
    refine le_antisymm ?_ ?_
    · rw [CF.le_K_submod (hU.sup him_fg)]
      have hKU := (CF.le_K_submod hU).mp le_rfl
      have hle_m := (kerMap_le (CF.matAct M) (CF.K_submod U hU)).trans hKU.1
      refine ⟨hle_m, fun w hw v hv => ?_⟩
      obtain ⟨u₁, hu₁, u₂, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw
      have h1 : (kerMap (CF.matAct M) (CF.K_submod U hU)).pull (CF.colAct (CF.liftCol u₁)) = ⊥ :=
        le_bot_iff.mp ((pull_mono _ (kerMap_le _ _)).trans_eq (hKU.2 u₁ hu₁ _ (CF.mk_liftCol u₁)))
      let ly := CF.liftCol y
      let Mly : Fin r → Ainf p := fun j => ∑ k : Fin m, M j k * ly k
      have h2 : (kerMap (CF.matAct M) (CF.K_submod U hU)).pull (CF.colAct Mly) = ⊥ := by
        have hcomp : ∀ᶠ i in u, ∀ x : CF.X i,
            CF.colAct Mly i x = ((CF.matAct M i).comp (CF.colAct ly i)) x := by
          have hall : ∀ᶠ i in u, ∀ j : Fin r,
              CF.C.rep (Mly j) i = ∑ k : Fin m, CF.C.rep (M j k) i * CF.C.rep (ly k) i := by
            rw [Filter.eventually_all]
            intro j
            have hmul : ∀ k : Fin m, ∀ᶠ i in u, CF.C.rep (M j k * ly k) i = CF.C.rep (M j k) i * CF.C.rep (ly k) i :=
              fun k => CF.C.mul (M j k) (ly k)
            have hsum : ∀ (s : Finset (Fin m)), ∀ᶠ i in u,
                CF.C.rep (∑ k ∈ s, M j k * ly k) i = ∑ k ∈ s, CF.C.rep (M j k * ly k) i := by
              intro s
              induction s using Finset.induction_on with
              | empty => simpa using CF.C.zero
              | @insert a s ha ih =>
                filter_upwards [CF.C.add (M j a * ly a) (∑ k ∈ s, M j k * ly k), ih] with i h1 h2
                rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, h2]
            filter_upwards [hsum Finset.univ, Filter.eventually_all.mpr hmul] with i hs hm
            rw [hs]; exact Finset.sum_congr rfl fun k _ => hm k
          filter_upwards [hall] with i hi x
          ext j
          simp only [matAct, colAct, AddMonoidHom.pi_apply, AddMonoidHom.coe_finsetSum,
            Finset.sum_apply, AddMonoidHom.coe_comp, Function.comp_apply, Pi.evalAddMonoidHom_apply,
            Coeff.act_apply, hi j, Finset.sum_mul, mul_assoc]
        rw [pull_congr (kerMap (CF.matAct M) (CF.K_submod U hU)) hcomp, ← pull_pull, pull_kerMap, pull_bot]
      rw [CF.pull_colAct_congr hle_m (w := CF.liftCol u₁ + Mly) (fun j => by
        rw [hv j]
        change _ = Ideal.Quotient.mk _ (CF.liftCol u₁ j + Mly j)
        rw [map_add, CF.mk_liftCol]
        simp only [Mly, Mbar, matBar, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, Pi.add_apply]
        congr 1; exact Finset.sum_congr rfl fun k _ => by rw [CF.mk_liftCol])]
      exact le_bot_iff.mp ((CF.pull_colAct_add_le _ _ _).trans (by rw [h1, h2, bot_sup_eq]))
    · rw [le_kerMap]
      refine ⟨CF.K_submod_antitone hU (hU.sup him_fg) le_sup_left, ?_⟩
      -- Show `matAct M` kills `K_{U ⊔ range Mbar}` via `sumHom` of the `m` columns of `M`!
      have hcols : ∀ k : Fin m,
          (CF.K_submod (U ⊔ LinearMap.range Mbar) (hU.sup him_fg)).pull
            (CF.colAct (fun j => M j k)) = ⊥ := by
        intro k
        refine ((CF.le_K_submod (hU.sup him_fg)).mp le_rfl).2 (Mbar (Pi.single k 1))
          (Submodule.mem_sup_right ⟨Pi.single k 1, rfl⟩) (fun j => M j k) fun j => ?_
        simp only [Mbar, matBar, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'; simp [Pi.single_eq_of_ne hk']
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have hsum_bot := (pull_sumHom_eq_bot_iff (fun k : Fin m => CF.colAct (fun j => M j k)) _).mpr hcols
      have heq : ∀ i (y : Fin m → CF.X i),
          CF.matAct M i y = sumHom (fun k : Fin m => CF.colAct (fun j => M j k)) i y := fun i y => by
        ext j
        simp only [matAct, sumHom, colAct, AddMonoidHom.pi_apply, AddMonoidHom.coe_finsetSum,
          Finset.sum_apply, AddMonoidHom.coe_comp, Function.comp_apply, Pi.evalAddMonoidHom_apply,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [pull_congr _ (Eventually.of_forall heq)]
      exact hsum_bot
  have hdrop := cap_pull_add_cap_kerMap (CF.matAct M) (CF.K_submod U hU)
  rw [hker_eq, CF.cap_K_submod U hU, CF.cap_K_submod (U ⊔ LinearMap.range Mbar) (hU.sup him_fg)] at hdrop
  rw [CF.cap_K_submod (U.comap Mbar) hpre]
  -- Algebraic identity: `wlen (D^r / U) - wlen (D^r / (U ⊔ range Mbar)) = wlen (D^m / Mbar⁻¹(U))`!
  let φ : (Fin m → CF.D) →ₗ[CF.D] ((Fin r → CF.D) ⧸ U) := U.mkQ.comp Mbar
  let π : ((Fin r → CF.D) ⧸ U) →ₗ[CF.D] ((Fin r → CF.D) ⧸ (U ⊔ LinearMap.range Mbar)) :=
    Submodule.factor le_sup_left
  have hker_φ : LinearMap.ker φ = U.comap Mbar := by
    ext y; simp [φ, LinearMap.mem_ker, Submodule.mem_comap, Submodule.Quotient.mk_eq_zero]
  let eIm : ((Fin m → CF.D) ⧸ U.comap Mbar) ≃ₗ[CF.D] LinearMap.range φ :=
    (Submodule.quotEquivOfEq _ _ hker_φ.symm).trans (LinearMap.quotKerEquivRange φ)
  let ι : ((Fin m → CF.D) ⧸ U.comap Mbar) →ₗ[CF.D] ((Fin r → CF.D) ⧸ U) :=
    (LinearMap.range φ).subtype.comp eIm.toLinearMap
  have hinj : Function.Injective ι := Subtype.val_injective.comp eIm.injective
  have hsurj : Function.Surjective π := Submodule.factor_surjective le_sup_left
  have hex : LinearMap.range ι = LinearMap.ker π := by
    ext q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    change (∃ y, ι y = Submodule.Quotient.mk x) ↔ Submodule.Quotient.mk x = (0 : _ ⧸ (U ⊔ LinearMap.range Mbar))
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y, hy⟩
      have hmem : (Submodule.Quotient.mk x : (Fin r → CF.D) ⧸ U) ∈ LinearMap.range φ :=
        hy ▸ (eIm y).2
      obtain ⟨z, hz⟩ := hmem
      have hdiff : Mbar z - x ∈ U := (Submodule.Quotient.eq U).mp hz
      rw [show x = -(Mbar z - x) + Mbar z by abel]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (U.neg_mem hdiff))
        (Submodule.mem_sup_right ⟨z, rfl⟩)
    · intro hx
      obtain ⟨u₁, hu₁, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
      have hmem : (Submodule.Quotient.mk (u₁ + Mbar z) : (Fin r → CF.D) ⧸ U) ∈ LinearMap.range φ := by
        refine ⟨z, ?_⟩
        change Submodule.Quotient.mk (Mbar z) = Submodule.Quotient.mk (u₁ + Mbar z)
        rw [Submodule.Quotient.eq]
        simpa using U.neg_mem hu₁
      exact ⟨eIm.symm ⟨_, hmem⟩, by simp [ι]⟩
  have hadd := wlen_add_of_exact CF.hz CF.hL (isFP_quot_of_fg (isFP_free CF.D m) hpre)
    (isFP_quot_of_fg (isFP_free CF.D r) hU) (isFP_quot_of_fg (isFP_free CF.D r) (hU.sup him_fg))
    ι π hinj hsurj hex
  have hmul := congrArg (CF.R_I * ·) hadd
  linarith

end ColumnFrame

end ColumnCapacity

/-! ## Exact `p`-multiplication loss on a single `Build.base` coordinate -/

section BaseLossP

open OAI.NumberTheory.Beal.Jets.Over

private lemma coeff_rep_natCast {ι : Type} {u : Ultrafilter ι} {R : Type} [CommRing R]
    {X : ι → Type} [∀ i, CommRing (X i)] (C : Coeff u R X) (n : ℕ) :
    ∀ᶠ i in u, C.rep (n : R) i = (n : X i) := by
  induction n with
  | zero => simpa using C.zero
  | succ n ih =>
    filter_upwards [ih, C.one, C.add (n : R) 1] with i h1 h2 h3
    rw [Nat.cast_succ, Nat.cast_succ, h3, h1, h2]

private lemma cap_prod_base {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} [Z.WindowLaws] {b : Budget v.resPrime}
    {I : Sector} (P : BProbe Z.series I (Build.T Z b.n)) :
    (Finset.univ.sup (fun k : Ix K => P.pull (fun _ => proj k))).cap =
      (Module.finrank ℚ K : ℝ) * P.cap := by
  let Q : Probe Z.series I (fun i => Ix K → Build.T Z b.n i) :=
    Probe.pi (fun _ : Ix K => P.raw)
  have hraw : (Finset.univ.sup (fun k : Ix K => P.pull (fun _ => proj k))).raw =
      Q.pull 0 (fun _ => equiv.toAddMonoidHom) := by
    unfold Q
    apply le_antisymm <;> refine Probe.le_iff.mpr fun W x hx => ?_
    · rw [World.has_pull, World.has_pi] at hx
      exact (has_finset_sup_pull _ _ _).mpr ⟨hx.1, fun k _ => hx.2 k⟩
    · rw [World.has_pull, World.has_pi]
      obtain ⟨ht, hk⟩ := (has_finset_sup_pull _ _ _).mp hx
      exact ⟨ht, fun k => hk k (Finset.mem_univ k)⟩
  have htap : Probe.tap 0 ≤ Q := Probe.le_iff.mpr fun W z hz =>
    World.has_tap.mpr ⟨hz.typed, World.at_pi.mpr fun k =>
      (World.has_tap.mp ((World.has_pi.mp hz k).mono P.floor)).2⟩
  have hcap : (Finset.univ.sup (fun k : Ix K => P.pull (fun _ => proj k))).cap =
      ∑ _k : Ix K, P.cap := by
    apply BProbe.scale_inj Z.U I
    rw [BProbe.scale_cap, hraw, ← Probe.cap_zero,
      Probe.cap_pull_of_surjective _ _ htap (Eventually.of_forall fun _ => equiv.surjective),
      Probe.cap_zero, map_sum]
    simp only [Q, Probe.len_pi, BProbe.scale_cap]
  rw [hcap, Finset.sum_const]
  simp [Ix]

/-- Exact `p`-multiplication loss on one copy of `Build.base Z hκ b I g` (`= g.area`),
deduced from `MultiLayerPack.loss_p_F` by dividing by `finrank ℚ K`. -/
theorem loss_p_base {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ)
    (b : Budget v.resPrime) {P : Prism v.resPrime K}
    (T : Frame Z.series P b)
    (e : ∀ i, Build.X Z b i ≃+* T.X i)
    (hF : ∀ I g, (T.F I g).pull (fun i => (e i).toAddMonoidHom) = Build.mainProbe Z hκ b I g)
    (I : Sector) (g : Strip b) :
    (Build.base Z hκ b I g).cap -
      ((Build.base Z hκ b I g).pull (fun _ => AddMonoidHom.mulLeft (v.resPrime.val : Build.T Z b.n _))).cap =
      g.area := by
  have hloss := loss_p_F T I g
  rw [Coeff.loss, Coeff.star] at hloss
  have hsurj : ∀ᶠ i in Z.U, Function.Surjective (fun x => (e i).toAddMonoidHom x) :=
    Eventually.of_forall fun i => (e i).surjective
  have hcap_F : (T.F I g).cap = (Build.mainProbe Z hκ b I g).cap := by
    rw [← hF I g, cap_pull _ _ hsurj]
  let B := Build.base Z hκ b I g
  let Bp := B.pull (fun i => AddMonoidHom.mulLeft (v.resPrime.val : Build.T Z b.n i))
  have hpull_p : ((T.F I g).pull (T.C.act (v.resPrime.val : P.R))).pull
      (fun i => (e i).toAddMonoidHom) =
      Finset.univ.sup (fun k : Ix K => Bp.pull (fun _ => proj k)) := by
    rw [pull_pull]
    have hcomm : ∀ᶠ i in Z.U, ∀ x : Build.X Z b i,
        T.C.act (v.resPrime.val : P.R) i (e i x) =
          e i ((v.resPrime.val : Build.X Z b i) * x) := by
      filter_upwards [coeff_rep_natCast T.C v.resPrime.val] with i hi x
      change T.C.rep (v.resPrime.val : P.R) i * e i x = _
      rw [hi, map_mul, map_natCast]
    have h1 : (T.F I g).pull (fun i => (T.C.act (v.resPrime.val : P.R) i).comp (e i).toAddMonoidHom) =
        (Build.mainProbe Z hκ b I g).pull (fun i => AddMonoidHom.mulLeft (v.resPrime.val : Build.X Z b i)) := by
      rw [← hF I g, pull_pull]
      exact pull_congr (T.F I g) hcomm
    rw [h1, Build.mainProbe, pull_finset_sup]
    refine Finset.sup_congr rfl fun k _ => ?_
    rw [pull_pull, pull_pull]
    refine pull_congr B (Eventually.of_forall fun i x => ?_)
    change proj k ((v.resPrime.val : Build.X Z b i) * x) =
      (v.resPrime.val : Build.T Z b.n i) * proj k x
    rw [show (v.resPrime.val : Build.X Z b i) * x = (v.resPrime.val : ℕ) • x by simp [nsmul_eq_mul],
      map_nsmul, nsmul_eq_mul]
  have hcap_Fp : ((T.F I g).pull (T.C.act (v.resPrime.val : P.R))).cap =
      (Module.finrank ℚ K : ℝ) * Bp.cap := by
    rw [← cap_pull (fun i => (e i).toAddMonoidHom) _ hsurj, hpull_p]
    exact cap_prod_base Bp
  have hcap_B : (Build.mainProbe Z hκ b I g).cap = (Module.finrank ℚ K : ℝ) * B.cap :=
    cap_prod_base B
  rw [hcap_F, hcap_B, hcap_Fp] at hloss
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  change B.cap - Bp.cap = g.area
  nlinarith

end BaseLossP

end TwoBand.Jets

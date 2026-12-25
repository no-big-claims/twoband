import TwoBand.Calibration.PeriodPackets
import TwoBand.Calibration.PeriodBand

/-!
Prices for auxiliary readings that are uniformly approximable from
above by finite tap lists. Infima are over the same lists in every
model. This allows different auxiliary alphabets on the two sides of a
comparison and avoids choosing an approximation separately in each lab.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period
open Real NumberField Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y}

/-- A reading on the same variables across series. -/
structure Background {X : Type} [Finite X] [Nonempty X] (A : Env X) where
  read : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u), Read L (fun _ => A)

namespace Background

def Upper (R : Background A) (a : Test K A) : Prop :=
  a.Taps ∧ ∀ {w : FinPlace K} {α : ℝ} (L : ScaledModel w α), R.read L.series ≤ a.read L

def Close (R : Background A) (a : Test K A) (ε : ℝ) : Prop :=
  R.Upper a ∧ ∀ {w : FinPlace K} {α : ℝ} (L : ScaledModel w α),
    (a.read L).UB (R.read L.series) (Asymptotic.const L.U ε)

def Approx (K : Type) [Field K] [NumberField K] (R : Background A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : Test K A, R.Close a ε

def empty (A : Env X) : Background A := ⟨fun _ => ⊥⟩

def join (R S : Background A) : Background A := ⟨fun L => R.read L ⊔ S.read L⟩

def pull (R : Background A) {f : Y → X} (_ : B.Local A f) : Background B :=
  ⟨fun L => (R.read L).comap (fun _ => f)⟩

theorem approx_empty : (empty A).Approx K := by
  intro ε hε
  refine ⟨0,⟨by simp [Test.Taps],fun _ => bot_le⟩,?_⟩
  intro w α L
  rw [Test.read_zero]
  exact (Read.le_iff_ub_zero.mp le_rfl).weaken (Asymptotic.const_nonneg.mpr hε.le)

variable {R S : Background A}

theorem Approx.join (hR : R.Approx K) (hS : S.Approx K) : (R.join S).Approx K := by
  intro ε hε
  obtain ⟨a,⟨hat,ha⟩,ha'⟩ := hR _ (half_pos hε)
  obtain ⟨b,⟨hbt,hb⟩,hb'⟩ := hS _ (half_pos hε)
  refine ⟨a + b,⟨(Test.all_add ..).mpr ⟨hat,hbt⟩,?_⟩,?_⟩
  · intro w α L
    rw [Test.read_add]
    exact sup_le_sup (ha L) (hb L)
  · intro w α L
    rw [Test.read_add]
    have h := (ha' L).sup (hb' L)
    rw [← map_add,add_halves] at h
    exact h

theorem Approx.pull (hR : R.Approx K) {f : Y → X} (hf : B.Local A f) :
    (R.pull hf).Approx K := by
  intro ε hε
  obtain ⟨a,⟨hat,ha⟩,ha'⟩ := hR _ hε
  refine ⟨a.pull hf,⟨pull_taps hf hat,?_⟩,?_⟩
  · intro w α L
    rw [Test.read_pull]
    exact Read.comap_mono (.of_forall fun _ => hf) (ha L)
  · intro w α L
    rw [Test.read_pull]
    exact (ha' L).comap (.of_forall fun _ => hf)

/-- Total price before subtracting the background. -/
def total (R : Background A) (b : TestPrice K) (m : Test K A) : ℝ :=
  sInf {z : ℝ | ∃ a : Test K A, R.Upper a ∧ b.cost (m+a) = z}

/-- Price of a list relative to the auxiliary readings. -/
def net (R : Background A) (b : TestPrice K) (m : Test K A) : ℝ :=
  R.total b m - R.total b 0

variable {b : TestPrice K} [Profiles]

theorem total_le (hb : b.At v κ) {a : Test K A} (ha : R.Upper a) (m : Test K A) :
    R.total b m ≤ b.cost (m+a) := by
  unfold total
  refine csInf_le ?_ ⟨a,ha,rfl⟩
  exact ⟨0,by rintro _ ⟨t,_,rfl⟩; exact hb.cost_nonneg _⟩

theorem close_le (hb : b.At v κ) {a : Test K A} {ε : ℝ} (ha : R.Close a ε)
    (m : Test K A) : b.cost (m+a) ≤ R.total b m + ε := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (show {z : ℝ | ∃ t, R.Upper t ∧ b.cost (m+t) = z}.Nonempty from
    ⟨_,a,ha.1,rfl⟩)
  rintro _ ⟨t,ht,rfl⟩
  rw [sub_le_iff_le_add]
  apply hb.cost_le_of_ub
  intro L
  rw [Test.read_add,Test.read_add]
  exact ((ha.2 L).mono le_rfl (ht.2 L)).sup_left _

theorem net_close (hb : b.At v κ) {a : Test K A} {ε : ℝ} (ha : R.Close a ε)
    (m : Test K A) : |R.net b m - (b.cost (m+a) - b.cost a)| ≤ ε := by
  have h₀ := total_le hb ha.1 0
  have h₁ := close_le hb ha 0
  rw [zero_add] at h₀ h₁
  rw [net,abs_le]
  constructor <;> linarith only [h₀,h₁,total_le hb ha.1 m,close_le hb ha m]

/-- In a single lab the extended total is exactly the joint reading. -/
theorem const_total (hR : R.Approx K) (L : ScaledModel v κ) (m : Test K A) :
    Asymptotic.const L.U (R.total L.testPrice m) = (m.read L ⊔ R.read L.series).cost := by
  apply le_antisymm
  · apply Asymptotic.le_of_forall_le_add_const
    intro ε hε
    obtain ⟨a,ha⟩ := hR ε hε
    have hu := (Asymptotic.const_le (u := L.U)).mpr (total_le L.testPrice_at ha.1 m)
    rw [L.const_testPrice,Test.read_add] at hu
    exact hu.trans ((ha.2 L).sup_left _).cost
  · apply Asymptotic.le_of_forall_le_add_const
    intro ε hε
    obtain ⟨a,ha⟩ := hR ε hε
    have hu := (Asymptotic.const_le (u := L.U)).mpr (close_le L.testPrice_at ha m)
    rw [L.const_testPrice,Test.read_add,map_add] at hu
    exact (Read.cost_mono (sup_le_sup le_rfl (ha.1.2 L))).trans hu

theorem const_net (hR : R.Approx K) (L : ScaledModel v κ) (m : Test K A) :
    Asymptotic.const L.U (R.net L.testPrice m) =
      (m.read L ⊔ R.read L.series).cost - (R.read L.series).cost := by
  rw [net,map_sub,const_total hR,const_total hR,Test.read_zero,bot_sup_eq]

/-- Comparison passes to any price simulated by the labs. The ordinary
test approximants are fixed before the lab is chosen. -/
theorem transfer (hb : b.At v κ) (hR : R.Approx K) {Q : Background B} (hQ : Q.Approx K)
    {m : Test K A} {n : Test K B} {D E : ℝ}
    (h : ∀ L : ScaledModel v κ,
      (m.read L ⊔ R.read L.series).cost - (R.read L.series).cost + Asymptotic.const L.U D ≤
      (n.read L ⊔ Q.read L.series).cost - (Q.read L.series).cost + Asymptotic.const L.U E) :
    R.net b m + D ≤ Q.net b n + E := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have he : 0 < ε / 4 := by positivity
  obtain ⟨a,ha⟩ := hR _ he
  obtain ⟨c,hc⟩ := hQ _ he
  have ht : b.cost (m+a) - b.cost a + D ≤ b.cost (n+c) - b.cost c + E + ε / 2 := by
    transfer_price hb
    intro L
    have hL := h L
    rw [← const_net hR, ← const_net hQ, ← map_add, ← map_add, Asymptotic.const_le] at hL
    linarith only [hL,(abs_le.mp (net_close L.testPrice_at ha m)).1,
      (abs_le.mp (net_close L.testPrice_at hc n)).2]
  linarith only [ht,(abs_le.mp (net_close hb ha m)).2,(abs_le.mp (net_close hb hc n)).1]

variable (P : System K)

omit [Profiles] in
/-- The background itself has identical warm and cold price, even
when it is only a limit of tap lists. -/
theorem total_zero (R : Background A) (hκ : 0 < κ) :
    R.total (P.W v κ) 0 = R.total P.C 0 := by
  unfold total
  congr 1
  ext z
  constructor
  · rintro ⟨a,h,rfl⟩
    exact ⟨a,h,by rw [zero_add,P.taps v hκ h.1]⟩
  · rintro ⟨a,h,rfl⟩
    exact ⟨a,h,by rw [zero_add,P.taps v hκ h.1]⟩

theorem net_dom (hR : R.Approx K) (hκ : 0 < κ) {m : Test K A} (hm : m.Pure) :
    R.net (P.W v κ) m ≤ R.net P.C m := by
  rw [net,net,total_zero P R hκ]
  refine sub_le_sub ?_ le_rfl
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨a,ha⟩ := hR ε hε
  exact (total_le (P.W_transfer v hκ) ha.1 m).trans
    ((P.dom v hκ ((Test.all_add ..).mpr ⟨hm,ha.1.1.pure⟩)).trans
      (close_le P.C_transfer ha m))

theorem net_pf (hR : R.Approx K) (hκ : 0 < κ) {m : Test K A} (hm : m.Pure) :
    R.net P.C m ≤ R.net (P.W v κ) m + κ * (m.fee / v.place.weight) := by
  rw [net,net,total_zero P R hκ]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨a,ha⟩ := hR ε hε
  have h := P.pf_single v hκ (t := m+a) ((Test.all_add ..).mpr ⟨hm,ha.1.1.pure⟩)
  rw [map_add,ha.1.1.fee,add_zero] at h
  linarith only [h, total_le P.C_transfer ha.1 m,close_le (P.W_transfer v hκ) ha m]

/-- A comparison of model readings at a positive scale gives a comparison of
net prices at scale zero. The only extra charge comes from the old test. -/
theorem cold (hκ : 0 < κ)
    (hR : R.Approx K) {Q : Background B} (hQ : Q.Approx K)
    {m : Test K A} {n : Test K B} (hm : m.Pure) (hn : n.Pure) {D E : ℝ}
    (h : ∀ L : ScaledModel v κ,
      (m.read L ⊔ R.read L.series).cost - (R.read L.series).cost + Asymptotic.const L.U D ≤
      (n.read L ⊔ Q.read L.series).cost - (Q.read L.series).cost + Asymptotic.const L.U E) :
    R.net P.C m + D ≤ Q.net P.C n + (E + κ * (m.fee / v.place.weight)) := by
  have ha := transfer (P.W_transfer v hκ) hR hQ h
  linarith only [ha,net_pf (v := v) P hR hκ hm,net_dom (v := v) P hQ hκ hn]

end Background

end TwoBand.Calibration.Period

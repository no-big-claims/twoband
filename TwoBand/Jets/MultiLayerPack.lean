import TwoBand.Jets.ArbitraryOrder
import OAI.NumberTheory.Beal.JetBounds.Gate
import OAI.NumberTheory.Beal.JetBounds.Tile
import OAI.NumberTheory.Beal.JetBounds.Frobenius

/-!
# M1.3a · Arbitrary-Order Jet Rules (`spectral-main.tex` §6.4 `thm:B1`)

Establishes the full arbitrary-order jet calculus on `Frame L P b`:
* `cap_star_p_F`, `loss_p_F`, `full_p`: exact `p`-multiplication loss `finrank ℚ K * g.area`
  on the master profile `T.F I g`.
* `correct_order`, `gate_min`, `gate_add`, `gate_left`: arbitrary-order binary multiplication
  gates (`thm:B1 (iv)`).
* `jet_transfer_le`: universal arbitrary-order slot-to-slot transfer `T.jet I s₁ k g ≤ T.jet I s₀ j g`
  under `g.Low ((j - k + 1) * P.w s₁ (P.eta s₀))`, plus `jet_frob_le` (`thm:B1 (v)`).
* `lit_block'`, `cost_tile'`, `kill_jet_p_pow`: arbitrary-order literal reduction, tile
  saturation (`thm:B1 (vi)`), and `p`-power precision (`eq:B4precision`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Jets

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open OAI.NumberTheory.Transcendence.Arith
open NumberField Filter
open scoped Classical

section FrameVars

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)

/-! ## Exact `p`-multiplication loss on `T.F` -/

section LossP

theorem loss_p_ge (g : Strip b) :
    Module.finrank ℚ K * g.area ≤ T.C.loss (p.val : P.R) (T.F I g) := by
  have hb : 0 < b.n := Nat.lt_of_lt_of_le (by decide) b.big
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hb : (0 : ℝ) < b.n)
  rw [← T.cap_F I, ← T.C.loss_of_kill (T.nilp_p I (T.F I g))]
  exact T.C.loss_pow (T.stable_F I g) _ _

theorem cap_star_p_F (g : Strip b) :
    (T.C.star (p.val : P.R) (T.F I g)).cap =
      ((b.n : ℝ) - 1) * Module.finrank ℚ K * g.area := by
  refine T.saturation I (A := fun g => T.C.star (p.val : P.R) (T.F I g))
    (Curved.pull (T.interp_F I) _) (fun g => T.C.star_le (T.stable_F I _) _)
    (fun f g => by rw [T.F_sup, Coeff.star_sup]) _ (threshold_pos p 0) ?_ ?_ g
  · intro g
    rw [T.C.cap_star, T.cap_F, mul_assoc, sub_mul, one_mul]
    exact sub_le_sub_left (loss_p_ge T I g) _
  · intro g D t hd hf hl
    have hb : 1 ≤ b.n := le_trans (by decide) b.big
    rw [T.star_p I (m := 0) hl le_rfl]
    have he := T.lit_xi_pow I (m := 0) hd hf hl 1 (b.n - 1) (by omega)
    rw [pow_one] at he
    refine le_trans ?_ (cap_pull_le T.lit _)
    rw [he, cap_pull _ _ (surj_down _), cap_tap_prime K p _ hf.1, hf.area,
      hd.len, Nat.cast_sub hb, Nat.cast_one, mul_assoc]

theorem loss_p_F (g : Strip b) :
    T.C.loss (p.val : P.R) (T.F I g) = Module.finrank ℚ K * g.area := by
  rw [Coeff.loss, T.cap_F, cap_star_p_F T I, mul_assoc, sub_mul, one_mul, sub_sub_cancel]

theorem full_p (g : Strip b) :
    T.C.Full (p.val : P.R) b.n (T.F I g) :=
  ⟨T.stable_F I g, T.nilp_p I (T.F I g), by rw [loss_p_F T I, T.cap_F]⟩

end LossP

/-! ## Arbitrary-order multiplication gates (`thm:B1 (iv)`) -/

section Gates

variable {s : Slot p K} {f g k : Strip b} {a : Angle} {c : Cut} {W : World L} {x y : W.Val T.X}

theorem etaVal_pow_eq (W : World L) (s : Slot p K) (j : ℕ) :
    ∀ᶠ i in u, ((T.etaVal W s) ^ j) i = fun _ => T.C.rep (P.eta s ^ j) i := by
  induction j with
  | zero =>
    filter_upwards [T.C.one] with i hi
    funext ω
    simp [hi]
  | succ j ih =>
    filter_upwards [ih, T.C.mul (P.eta s ^ j) (P.eta s)] with i hi hm
    funext ω
    rw [pow_succ, pow_succ, hm]
    change ((T.etaVal W s) ^ j) i ω * T.etaVal W s i ω = T.C.rep (P.eta s ^ j) i * T.C.rep (P.eta s) i
    rw [hi]
    rfl

theorem supply_eta_pow {A : BProbe L c.J T.X} (j : ℕ)
    (hx : W.Supplies c (T.C.star (P.eta s ^ j) A) x) :
    W.Supplies c A ((T.etaVal W s) ^ j * x) := by
  have h1 : W.Supplies c A (fun i ω => T.C.rep (P.eta s ^ j) i * x i ω) :=
    World.Supplies.image hx
  refine h1.congr ?_
  filter_upwards [etaVal_pow_eq T W s j] with i hi
  funext ω
  change T.C.rep (P.eta s ^ j) i * x i ω = ((T.etaVal W s) ^ j) i ω * x i ω
  rw [hi]

theorem star_eta_pow_jet (s : Slot p K) (k j : ℕ) (h : k + j ≤ b.n) (g : Strip b) :
    T.C.star (P.eta s ^ k) (T.jet I s (k + j) g) = T.jet I s j g := by
  induction k with
  | zero =>
    rw [pow_zero, zero_add, Coeff.star_one]
  | succ k ih =>
    rw [pow_succ', Coeff.star_mul, show k + 1 + j = (k + j) + 1 by omega,
      cancel_jet_succ T I s (k + j) (by omega), ih (by omega)]

/-- Kernel witness decomposition for an arbitrary-order jet (`2 * j ≤ b.n`). -/
theorem correct_order (hs : s.1 ≤ b.shifts) {j : ℕ} (hj : 2 * j ≤ b.n)
    (hx : W.Has (T.jet I s j f).raw x) :
    ∃ x' e, W.Has (T.F I f).raw x' ∧ W.Has (Probe.tap 0 : Probe L I _) e ∧
      x = x' + (T.etaVal W s) ^ j * e := by
  rw [jet_eq_ker' T I hs hj, Coeff.has_ker] at hx
  obtain ⟨e, he, hsub⟩ := hx
  refine ⟨x - (T.etaVal W s) ^ j * e, e, ?_, he, (sub_add_cancel ..).symm⟩
  refine hsub.congr ?_
  filter_upwards [etaVal_pow_eq T W s j] with i hi
  funext ω
  change x i ω - T.C.rep (P.eta s ^ j) i * e i ω = x i ω - ((T.etaVal W s) ^ j) i ω * e i ω
  rw [hi]

private theorem mul_expand_four {R : Type*} [CommRing R] {x y d₁ d₂ x' y' e z : R}
    (hx : x = x' + d₁ * e) (hy : y = y' + d₂ * z) :
    x * y = x' * y' + d₁ * (e * y') + d₂ * (x' * z) + (d₁ * d₂) * (e * z) := by
  rw [hx, hy]; ring

theorem gate_strip_mono_right {f g₁ g₂ k : Strip b} (h : Strip.Gate a f g₁ k) (hle : g₁ ≤ g₂) :
    Strip.Gate a f g₂ k := by
  intro r₁ r₂ r hr hsum h₁ h₂
  have hr₂ : 0 < r₂ := lt_of_lt_of_le (mul_pos (Strip.ratio_pos a) hr) h₂.1
  exact (h hr hsum h₁ h₂).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hle r₂) hr₂.le))

theorem gate_strip_mono_left {f₁ f₂ g k : Strip b} (h : Strip.Gate a f₁ g k) (hle : f₁ ≤ f₂) :
    Strip.Gate a f₂ g k := by
  intro r₁ r₂ r hr hsum h₁ h₂
  have hr₁ : 0 < r₁ := lt_of_lt_of_le (mul_pos (Strip.ratio_pos a) hr) h₁.1
  exact (h hr hsum h₁ h₂).trans (add_le_add (mul_le_mul_of_nonneg_left (hle r₁) hr₁.le) le_rfl)

/-- Arbitrary-order additive multiplication gate (`thm:B1 (iv)`):
combining a `j₁`-jet and a `j₂`-jet produces a `(j₁ + j₂)`-jet. -/
theorem gate_add (hs : s.1 ≤ b.shifts) {j₁ j₂ : ℕ} (hj : 2 * (j₁ + j₂) ≤ b.n)
    (hf : Strip.Gate a f ⊥ k) (hg : Strip.Gate a ⊥ g k)
    (hx : W.Has (T.jet a.left s j₁ f).raw x)
    (hy : W.Has (T.jet a.right s j₂ g).raw y) :
    W.Supplies (output a) (T.jet a.mid s (j₁ + j₂) k) (x * y) := by
  obtain ⟨x', e, hx', he, ex⟩ := correct_order T a.left hs (by omega) hx
  obtain ⟨y', z, hy', hz, ey⟩ := correct_order T a.right hs (by omega) hy
  have heF : W.Has (T.F a.left ⊥).raw e := by rw [T.F_bot]; exact he
  have hzF : W.Has (T.F a.right ⊥).raw z := by rw [T.F_bot]; exact hz
  have hfg : Strip.Gate a f g k := gate_strip_mono_right hf bot_le
  rw [mul_expand_four ex ey, ← pow_add]
  refine (((((T.gate_F hfg hx' hy').mono (T.jet_le a.mid s (j₁ + j₂) k)).add
    (supply_eta_pow T j₁ ?_)).add
    (supply_eta_pow T j₂ ?_)).add
    (supply_eta_pow T (j₁ + j₂) ?_))
  · rw [star_eta_pow_jet T a.mid s j₁ j₂ (by omega)]
    exact (T.gate_F hg heF hy').mono (T.jet_le a.mid s j₂ k)
  · rw [add_comm j₁ j₂, star_eta_pow_jet T a.mid s j₂ j₁ (by omega)]
    exact (T.gate_F hf hx' hzF).mono (T.jet_le a.mid s j₁ k)
  · rw [kill_jet' T a.mid hs hj]
    exact World.supplies_bot_mul (c := output a) a.left_le a.right_le he hz

/-- Arbitrary-order minimum-order multiplication gate (requiring only `Strip.Gate a f g k`). -/
theorem gate_min (hs : s.1 ≤ b.shifts) {j₁ j₂ : ℕ} (hj₁ : 2 * j₁ ≤ b.n) (hj₂ : 2 * j₂ ≤ b.n)
    (hfg : Strip.Gate a f g k)
    (hx : W.Has (T.jet a.left s j₁ f).raw x)
    (hy : W.Has (T.jet a.right s j₂ g).raw y) :
    W.Supplies (output a) (T.jet a.mid s (min j₁ j₂) k) (x * y) := by
  obtain ⟨x', e, hx', he, ex⟩ := correct_order T a.left hs hj₁ hx
  obtain ⟨y', z, hy', hz, ey⟩ := correct_order T a.right hs hj₂ hy
  have hm : 2 * min j₁ j₂ ≤ b.n := by omega
  have hkill := kill_jet' T a.mid hs hm k
  rw [mul_expand_four ex ey, ← pow_add]
  refine (((((T.gate_F hfg hx' hy').mono (T.jet_le a.mid s (min j₁ j₂) k)).add
    (supply_eta_pow T j₁ ?_)).add
    (supply_eta_pow T j₂ ?_)).add
    (supply_eta_pow T (j₁ + j₂) ?_))
  · rw [T.C.kill_dvd hkill (pow_dvd_pow _ (min_le_left j₁ j₂))]
    exact World.supplies_bot_mul (c := output a) a.left_le a.right_le he (hy'.mono (floor _))
  · rw [T.C.kill_dvd hkill (pow_dvd_pow _ (min_le_right j₁ j₂))]
    exact World.supplies_bot_mul (c := output a) a.left_le a.right_le (hx'.mono (floor _)) hz
  · rw [T.C.kill_dvd hkill (pow_dvd_pow _ ((min_le_left j₁ j₂).trans (Nat.le_add_right j₁ j₂)))]
    exact World.supplies_bot_mul (c := output a) a.left_le a.right_le he hz

/-- Arbitrary-order one-sided gate: `jet j₁ f` and `jet j₂ g` give `jet j₁ k` whenever
`Strip.Gate a f ⊥ k` holds (no energy needed from `g`, useful when `j₂` absorbs `x' * z`). -/
theorem gate_left (hs : s.1 ≤ b.shifts) {j₁ j₂ : ℕ} (hj₁ : 2 * j₁ ≤ b.n) (hj₂ : 2 * j₂ ≤ b.n)
    (hf : Strip.Gate a f ⊥ k)
    (hx : W.Has (T.jet a.left s j₁ f).raw x)
    (hy : W.Has (T.jet a.right s j₂ g).raw y) :
    W.Supplies (output a) (T.jet a.mid s j₁ k) (x * y) := by
  obtain ⟨x', e, hx', he, ex⟩ := correct_order T a.left hs hj₁ hx
  obtain ⟨y', z, hy', hz, ey⟩ := correct_order T a.right hs hj₂ hy
  have hzF : W.Has (T.F a.right ⊥).raw z := by rw [T.F_bot]; exact hz
  have hfg : Strip.Gate a f g k := gate_strip_mono_right hf bot_le
  have hkill := kill_jet' T a.mid hs hj₁ k
  rw [mul_expand_four ex ey, ← pow_add]
  refine (((((T.gate_F hfg hx' hy').mono (T.jet_le a.mid s j₁ k)).add
    (supply_eta_pow T j₁ ?_)).add
    (supply_eta_pow T j₂ ?_)).add
    (supply_eta_pow T (j₁ + j₂) ?_))
  · rw [hkill]
    exact World.supplies_bot_mul (c := output a) a.left_le a.right_le he (hy'.mono (floor _))
  · by_cases hle : j₁ ≤ j₂
    · rw [T.C.kill_dvd hkill (pow_dvd_pow _ hle)]
      exact World.supplies_bot_mul (c := output a) a.left_le a.right_le (hx'.mono (floor _)) hz
    · have hsub : j₁ = j₂ + (j₁ - j₂) := by omega
      rw [hsub, star_eta_pow_jet T a.mid s j₂ (j₁ - j₂) (by omega)]
      exact (T.gate_F hf hx' hzF).mono (T.jet_le a.mid s (j₁ - j₂) k)
  · rw [T.C.kill_dvd hkill (pow_dvd_pow _ (Nat.le_add_right j₁ j₂))]
    exact World.supplies_bot_mul (c := output a) a.left_le a.right_le he hz

end Gates

/-! ## Universal arbitrary-order slot-to-slot and Frobenius transfer (`thm:B1 (v)`) -/

section Transfer

/-- **Universal arbitrary-order slot transfer (`lem:B4frob` / `thm:B1 (v)`):**
For ANY two distinct slots `s₀ ≠ s₁` and any `1 ≤ k ≤ j` (`2 * j ≤ b.n`),
if `g` has energy at most `(j - k + 1) * P.w s₁ (P.eta s₀)`, then
`T.jet I s₁ k g ≤ T.jet I s₀ j g`. -/
theorem jet_transfer_le {s₀ s₁ : Slot p K} (hne : s₁ ≠ s₀)
    (hs₀ : s₀.1 ≤ b.shifts) (hs₁ : s₁.1 ≤ b.shifts)
    {k j : ℕ} (hkj : k ≤ j) (hj : 2 * j ≤ b.n)
    {g : Strip b} (low : g.Low ((j - k + 1 : ℕ) * P.w s₁ (P.eta s₀))) :
    T.jet I s₁ k g ≤ T.jet I s₀ j g := by
  rw [jet_eq_ker' T I hs₀ hj]
  refine T.C.le_ker.mpr ⟨T.jet_le I s₁ k g, ?_⟩
  -- Write `P.eta s₀ = a + b * P.eta s₁` with `a = P.teich s₁.1 (P.ev s₁ (P.eta s₀))`.
  let a : P.R := P.teich s₁.1 (P.ev s₁ (P.eta s₀))
  have ha_t : P.isTeich a := P.isTeich_teich ..
  have ha_ev : P.ev s₁ a = P.ev s₁ (P.eta s₀) :=
    P.ev_teich s₁.1 s₁.2 _ (P.norm_ev_le_one ..)
  have ha_ne : a ≠ 0 := by
    intro h0
    have := congrArg (P.ev s₁) h0
    rw [ha_ev, map_zero] at this
    exact P.ev_eta_ne hne this
  have ha_w : P.w s₁ a = P.w s₁ (P.eta s₀) := by simp [Prism.w, ha_ev]
  have hdvd : P.eta s₁ ∣ P.eta s₀ - a := (P.ker s₁ _).mp (by rw [map_sub, ha_ev, sub_self])
  obtain ⟨c, hc⟩ := hdvd
  have hsplit : P.eta s₀ = a + P.eta s₁ * c := by linear_combination hc
  -- Expand `(a + P.eta s₁ * c)^j` via `add_pow`.
  rw [hsplit, add_comm, add_pow]
  refine T.C.kill_sum _ _ fun i hi => ?_
  by_cases hik : k ≤ i
  · -- `P.eta s₁ ^ k` divides `(P.eta s₁ * c)^i`, so `kill_jet'` kills this term!
    refine T.C.kill_dvd (kill_jet' T I hs₁ (by omega) g) ?_
    rw [mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (pow_dvd_pow _ hik) _) _) _
  · -- `i < k`, so `j - i ≥ j - k + 1`; `a^{j - k + 1}` kills `T.F I g` by `low`!
    have hge : j - k + 1 ≤ j - i := by omega
    have hane : a ^ (j - k + 1) ≠ 0 := by
      intro h0
      have := congrArg (P.ev s₁) h0
      rw [map_pow, map_zero] at this
      exact pow_ne_zero _ (P.teich_ne ha_t ha_ne s₁) this
    have hkill_a : T.C.star (a ^ (j - k + 1)) (T.jet I s₁ k g) = ⊥ := by
      refine T.C.kill_down (T.jet_le I s₁ k g) ?_
      rw [T.star_F I s₁ (P.teich_pow ha_t _) hane, P.w_pow, ha_w, Strip.tilt_eq_bot low, T.F_bot]
    refine T.C.kill_dvd hkill_a ?_
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ hge) _) _

end Transfer

/-! ## Arbitrary-order literal reduction, tile saturation, and `p`-power precision -/

section TileAndPrecision

theorem lit_block' {m j : ℕ} {g : Strip b} {D : Band} {t : ℝ}
    (hd : Period p D) (hf : g.Flat D t) (hl : g.Low (threshold p m)) (hj : j ≤ b.n) :
    (T.block I m j g).pull T.lit =
      (tap t).pull (down (pow_dvd_pow p.val hj)) :=
  T.lit_xi_pow I hd hf hl (b.n - j) j (by omega)

/-- Arbitrary-order tile saturation (`thm:B1 (vi)`): for ANY `j ≤ b.n`, every subprobe
`A ≤ T.block I m j g` on a simple strip `g` saturates its lifted-tile read cost. -/
theorem cost_tile' {m j : ℕ} (hm : m ≤ b.shifts) (hj : j ≤ b.n)
    (y : ModO K (p.val ^ j) → 𝓞 K) (hy : ∀ x, modO _ (y x) = x)
    {g : Strip b} (hs : g.Simple) {A : BProbe L I T.X} (ha : A ≤ T.block I m j g) :
    ((A.pull T.lit).read (fun _ x => modO _ (y x))).cost = scale u I A.cap := by
  rw [read_pull]
  refine cost_read_eq_of_le _ ha ?_
  have curved : Curved (T.block I m j) := Curved.pull (T.interp_F I) _
  refine Curved.cost_sat curved (j * Module.finrank ℚ K)
    (fun f => (cap_block' T I hm hj f).trans (mul_assoc ..).symm)
    _ (threshold_pos p m) ?_ hs
  intro f D t hd hf hl
  have e (i : ι) : (fun x => down (pow_dvd_pow p.val hj) i (modO _ (y x))) = id :=
    funext fun x => (down_modO ..).trans (hy x)
  rw [← read_pull, lit_block' T I hd hf hl hj, read_pull, funext e,
    cost_read_id, cap_tap_prime K p j hf.1, cap_block' T I hm hj,
    hf.area, hd.len]

/-- Arbitrary-order `p`-power precision (`eq:B4precision`): if `g` has energy at most
`e * threshold p i.1`, then `p^(e * j)` kills `T.jet I i j g`. -/
theorem kill_jet_p_pow {i : Slot p K} (hi : i.1 ≤ b.shifts) {j e : ℕ} (hj : 2 * j ≤ b.n)
    {g : Strip b} (hl : g.Low (e * threshold p i.1)) :
    T.C.star ((p.val ^ (e * j) : ℕ) : P.R) (T.jet I i j g) = ⊥ := by
  let a : P.R := (p.val : P.R)
  let t : P.R := P.teich i.1 p.val
  have k := T.C.kill_down (T.jet_le I i j g) (T.kill_teich_p_pow I i.1 e hl)
  have d : P.eta i ∣ a - t := (P.xi_def i.1) ▸ P.eta_dvd_xi i
  have d' : P.eta i ^ j ∣ (a ^ e - t ^ e) ^ j :=
    pow_dvd_pow_of_dvd (d.trans (sub_dvd_pow_sub_pow ..)) j
  have d'' : t ^ e ∣ (a ^ e) ^ j - (a ^ e - t ^ e) ^ j :=
    (dvd_of_eq (sub_sub_cancel (a ^ e) (t ^ e)).symm).trans (sub_dvd_pow_sub_pow ..)
  rw [Nat.cast_pow, pow_mul, T.C.star_congr (T.C.kill_dvd k d'')]
  exact T.C.kill_dvd (kill_jet' T I hi hj g) d'

end TileAndPrecision

end FrameVars

section TwistTransfer

/-- Arbitrary-order unramified Frobenius transfer (`thm:B1 (v)` for 1-step shift):
`T.jet I (m + 1, emb v (twist v τ)) k g ≤ T.jet I (m, emb v τ) j g`
when `g.Low ((j - k + 1) * threshold p (m + 1))`. -/
theorem jet_twist_order {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {v : FinPlace K} {P : Prism v.resPrime K}
    {b : Budget v.resPrime} (T : Frame L P b) (I : Sector)
    (hu : v.abv (discr K) = 1) {m k j : ℕ}
    (hm : m + 1 ≤ b.shifts) (hkj : k ≤ j) (hj : 2 * j ≤ b.n)
    (τ : Gal(K/ℚ)) {g : Strip b}
    (low : g.Low ((j - k + 1 : ℕ) * threshold v.resPrime (m + 1))) :
    T.jet I (m + 1, emb v (twist v τ)) k g ≤ T.jet I (m, emb v τ) j g := by
  let s₁ : Slot v.resPrime K := (m + 1, emb v (twist v τ))
  let s₀ : Slot v.resPrime K := (m, emb v τ)
  have hne : s₁ ≠ s₀ := by
    intro h
    have h1 : m + 1 = m := congrArg Prod.fst h
    omega
  have hw : P.w s₁ (P.eta s₀) = threshold v.resPrime (m + 1) := by
    have he : ‖P.ev s₁ (P.eta s₀)‖ = ‖(v.resPrime.val : ℂ_[v.resPrime])‖ :=
      P.contact_frob ((discr_norm v).trans hu) m _ _ (twist_spec v τ)
    rw [Prism.w, he, cp_norm_p, Real.log_inv, neg_neg]
    rfl
  rw [← hw] at low
  exact jet_transfer_le T I hne (show m ≤ b.shifts by omega) hm hkj hj low

end TwistTransfer

end TwoBand.Jets

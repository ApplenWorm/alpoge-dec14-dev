import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400

theorem w660423 {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (Z : σ → v936915) (p m : ℝ) (hm : 0 ≤ m) : w710721 S Z 0 0 0 p m := by
  refine ⟨∅, by simpa using hm, fun P hP _ E hE => ?_⟩
  have hζ := (S.w870895 P hP).smul E 0 0 hE.1
  simp only [_root_.smul_zero, w903466.zero_smul'] at hζ
  have hr := v746865.w817772 P (0 : ℝ≥0) (0 : A.M.F)
  simp only [w903466.zero_smul'] at hr
  simp [hζ, hr]

theorem w083213 : w643385 := by
  intro w763812 w037948 A d n K hN σ _ _
  have hL := w037948 K hN
  obtain ⟨-, -, -, -, -, -, -, -, -, w715561, w780057, -, -, w585517, w926150, -, -, -, -, -, -, w612138, -, -,
    w865119, w133295, -⟩ := w763812.rep
  obtain ⟨-, -, -, -, -, -, -, -, w942193, -⟩ := w763812.w946033
  have hπ : 0 < K.π := hN.w987722.1
  have hμ : 0 ≤ K.μ := hN.w837146
  have w999235 : ∀ {Z : σ → v936915} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e p m e' p' m' : ℝ},
      w710721 K.S Z a y e p m → e ≤ e' → p' ≤ p → m ≤ m' → w710721 K.S Z a y e' p' m' :=
    fun h he hp hm => w780057 K.S _ _ _ _ _ _ _ _ _ h he hp hm
  refine
    { mono := ?_, mv := ?_, off := ?_, box := ?_, smul := ?_, w456294 := ?_, zero := ?_, ext := ?_, w130928 := ?_ }
  · intro Z a y e e' i i' c c' h he hi hc
    exact ⟨hL.mono c c' y h.1 hc, w999235 h.2 he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ)⟩
  · intro Z a y e i c g hloc h
    exact ⟨(hL.mv g y h.1.1).2.2.1 c h.1,
      w585517 K.S Z (fun P E => K.S.ζ P E a) y e _ _ g h.2 (w715561 K.S a).1 hloc⟩
  · intro Z Z' a y e i c hoff h
    refine ⟨h.1, ?_⟩
    have h' := w926150 K.S Z (fun P E => K.S.ζ P E a) y e _ _ Z' K.π h.2 hoff
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = (i : ℝ) * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro Z a b y y' e e' i c c' h h' hcc
    have hlo : K.S.w135607 y := hL.low c y h.1 (le_trans (Nat.le_add_right c c') hcc)
    have w888618 : K.S.w135607 y' := hL.low c' y' h'.1 (le_trans (Nat.le_add_left c' c) hcc)
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, ?_⟩
    exact w999235 (w865119 K.S Z a b y y' e e' _ _ _ h.2 h'.2 hlo w888618) (by linarith [hN.w326564]) le_rfl
      (by push_cast; linarith [hN.w456622.2.1])
  · intro Z a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1) (Nat.mul_le_mul_right c (Nat.le_succ N)), ?_⟩
    have h' := w133295 K.S Z a y e _ _ (N : ℝ≥0) h.2
    rw [NNReal.coe_natCast] at h'
    have w595136 : (0 : ℝ) ≤ N * c * K.μ := mul_nonneg (by positivity) hμ
    exact w999235 h' le_rfl le_rfl (by push_cast; linarith)
  · intro Z a y e i hs h
    refine ⟨hL.w456294 y h.1.1 hs, ?_⟩
    have h' := w133295 K.S Z a y e _ _ (K.k : ℝ≥0) h.2
    rwa [NNReal.coe_natCast] at h'
  · intro Z i
    exact ⟨hL.zero, w660423 K.S Z _ _ (by simp)⟩
  · intro τ _ _ f Z a b y e i c hf hab hoff h
    refine ⟨h.1, w612138 K.S ⟨f, hf⟩ Z a y e _ _ ?_ hoff⟩
    have hb : (fun x : τ × Fin n => a (f x.1, x.2)) = b := funext fun x => hab x.1 x.2
    show w710721 K.S (Z ∘ f) (fun x : τ × Fin n => a (f x.1, x.2)) y e _ _
    rw [hb]
    exact h.2
  · intro Z a y e i c h
    have hs := w942193 K.S Z Z (fun P E => K.S.ζ P E a) y e _ _ 0 (fun _ => AddMonoidHom.id _) h.2
      (w715561 K.S a).1 ⟨∅, by simp, fun P _ _ => ⟨fun x => ⟨x, rfl⟩, fun ω => rfl⟩⟩
    rwa [add_zero] at hs

end w439130.E.w816080

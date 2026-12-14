import P.M39371
import P.M37035

noncomputable section

namespace w439130.w705092.Cone
open MvPolynomial NumberField Module w439130.V.w618655 w374723 v746865

private theorem w713741 {G : ℕ → ℕ} (h : w439130.V.w618655.w767388 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) (b + 2))) (h.2 b)

private theorem w466487 {G : ℕ → ℕ} (h : w439130.V.w618655.w767388 G) {b x y : ℕ} (hx : x ≤ b) (hy : y ≤ b) :
    x * y ≤ G b :=
  calc x * y ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := h.2 b

private theorem w383997 {G : ℕ → ℕ} (h : w439130.V.w618655.w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (Function.id_le_iterate_of_id_le (fun c => (w713741 h c).le) k b)

private theorem w586498 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : v992012 g P) (hg : g ≤ g') :
    v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem w211533 {e e' : ℕ} {σ K : Type} [CommRing K] {t : σ → K} (h : w536890 e t)
    (he : e ≤ e') : w536890 e' t := by
  obtain ⟨H, hH, hb, ht⟩ := h
  exact ⟨H, hH, w586498 hb he, ht⟩

private theorem w968506 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : w854558 g y x)
    (hg : g ≤ g') : w854558 g' y x :=
  w211533 h hg

private theorem w666759 {Q : System} {g g' : ℕ} (h : Q.v074912 g) (hg : g ≤ g') : Q.v074912 g' :=
  ⟨h.1.trans hg, fun i => ⟨w586498 (h.2 i).1 hg, fun S => ⟨w586498 ((h.2 i).2 S).1 hg,
    w586498 ((h.2 i).2 S).2 hg⟩⟩⟩

private theorem w462990 {n g g' : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n → K} (h : w678714 g z) (hg : g ≤ g') :
    w678714 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s, hs.trans hg, w, fun l => w968506 (hw l) hg, hgen⟩

private theorem w590140 {n r s s' : ℕ} {X : w523590 n} {e : Fin r → X.K} (h : X.w889322 s e) (hs : s ≤ s') :
    X.w889322 s' e :=
  ⟨h.1.trans hs, fun i => w968506 (h.2 i) hs⟩

private theorem w594278 {Q : System} {n s s' : ℕ} {X : w523590 n} {x : Fin Q.N → X.K} (h : Q.w131981 X s x)
    (hs : s ≤ s') : Q.w131981 X s' x := by
  obtain ⟨hQ, w217862, ⟨w167635, w749051, hc, hp₀, hτ⟩, hz⟩ := h
  refine ⟨w666759 hQ hs, w462990 w217862 hs, ⟨w167635, w749051, hc.trans (by exact_mod_cast hs), hp₀, hτ⟩,
    fun z hz' => ⟨w590140 (hz z hz').1 hs, fun p hp => ?_⟩⟩
  obtain ⟨a, ha, w462571⟩ := (hz z hz').2 p hp
  exact ⟨a, w968506 ha hs, w462571⟩

private theorem w028185 {n s s' : ℕ} {X : w523590 n} {E F : Type} [Field E] [Field F] [Algebra F E] {z : w267866 X.K E}
    (h : X.Over z F s) (hs : s ≤ s') : X.Over z F s' := by
  obtain ⟨hn, hτ, r, w, hw, hgen, hadj⟩ := h
  exact ⟨hn.trans hs, hτ, r, w, w590140 hw hs, hgen, hadj⟩

theorem w727987 : w691210 := by
  intro hP w121071 hSM G G' hG w807590 w601432 w644785 g Q hQ hL hF F _ _ w795580 x S w167635 hS w926297
  obtain ⟨hbase, -, hnz, -⟩ := hL.point F x w167635
  obtain ⟨p₀, hp₀, hx₀⟩ := hnz _ hbase
  have hwt : 0 < Q.wt p₀ := hL.weights.2.2 p₀ hp₀
  have hN : Q.N ≤ g := by have := hQ.1; omega
  obtain ⟨s, n, T, hgs, hnN, w246387, w647923, halg⟩ :=
    w807590 g Q.N F (fun p => Q.pow x p / Q.pow x p₀) hN
  have hs1 : s ≤ G s := (w713741 hG s).le
  have w702253 : ¬ w536890 (G (G^[3] s)) fun l => Q.pow x (T l) / Q.pow x p₀ := fun h =>
    w647923 (w211533 h (by
      rw [← Function.iterate_succ_apply' G 3 s]
      exact w383997 hG (by norm_num) s))
  obtain ⟨X, E, _, _, _, z, x', w900837, w549245, w960237, w319278, w743911, w976806, w694793⟩ :=
    w601432 s (G^[3] s) n Q F x p₀ T (w666759 hQ hgs) hL w167635 hwt hx₀ (hnN.trans (hN.trans hgs))
      (hs1.trans ((w713741 hG _).le.trans (w713741 hG _).le)) w702253 halg
  have := w900837
  have w344415 : G s ≤ G (G s) := (w713741 hG (G s)).le
  have w896317 : finrank ℚ E ≤ G (G s) := by
    rw [← Module.finrank_mul_finrank ℚ F E]
    exact w466487 hG (w795580.trans (hgs.trans hs1)) w549245
  obtain ⟨a, b, ha, hb, hfin, hle⟩ := w644785 (G (G s)) n Q X F E z x' S hL hF (w594278 w743911 w344415)
    (w028185 w960237 w344415) w896317 w319278 hS w694793 fun v w573381 hW => w121071 Q F E x (z.val ∘ x') S hL w976806 w926297 v w573381 hW
  obtain ⟨E₁, _, _, _, a₁, b₁, ha₁, hb₁, w554964, hle₁⟩ := hSM Q F E x (z.val ∘ x') _ hL w976806 ⟨a, b, ha, hb, hfin, hle⟩
  refine ⟨E₁, inferInstance, inferInstance, inferInstance, a₁, b₁, ha₁, hb₁, w554964, hle₁.trans ?_⟩
  have hprime : 0 ≤ w563039 S := (hP.1 F S S).1
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have w839725 : (g : ℝ) ≤ (G (G s) : ℝ) := by exact_mod_cast hgs.trans (hs1.trans w344415)
  have hε : (1 : ℝ) / ((G (G s) : ℕ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hB : (G (G (G s)) : ℝ) ≤ (G' g : ℝ) := by
    have : G (G (G s)) ≤ G^[99] s := by
      show G^[3] s ≤ _
      exact w383997 hG (by norm_num) s
    exact_mod_cast this.trans w246387
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  gcongr

end w439130.w705092.Cone

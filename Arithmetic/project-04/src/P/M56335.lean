module
public import P.M30898
public import P.M83915

@[expose] public section

noncomputable section
namespace w439130.v875870.w604267.w713173
open w351061 w439130.V w439130.V.w618655 w439130.V.w214750.v518328

variable {G : ℕ → ℕ}

theorem w496146 (hG : w767388 G) (b : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG.v269580 _).le

def w639059 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    w198150 :=
  ⟨P.K, Fin P.n, P.x ∘ T, h⟩

theorem v815322 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : w260337 g P T) :
    P.n ≤ g ∧ P.M + 1 ≤ g := by
  obtain ⟨j₀, -⟩ := P.proper
  have hr : 1 ≤ P.r := Fin.pos j₀
  have hM : P.M + 1 ≤ g := by have := hP.1; omega
  have hinj : Function.Injective T := fun a c h => hP.2.1.injective (by simp [h])
  have := Fintype.card_le_of_injective T hinj
  simp only [Fintype.card_fin] at this
  exact ⟨by omega, hM⟩

theorem w872400 (hG : w767388 G) (w727006 : v074912.v602443 G) (E : w198150) {g : ℕ} {a b : E.K}
    (ha : w854558 g E.y a) (hb : w854558 g E.y b) : w854558 (G (G g)) E.y (a / b) := by
  have hb' := (w727006.1 E g b b hb hb).2.2.2.1
  have ha' := w329409.w461013.w968506 ha (hG.v269580 g).le
  rw [div_eq_mul_inv]
  exact (w727006.1 E (G g) a b⁻¹ ha' hb').2.1

theorem w794293 (w727006 : v074912.v602443 G) (E : w198150) {g : ℕ} {a : E.K} (ha : w854558 g E.y a) :
    w854558 (G g) E.y a⁻¹ :=
  (w727006.1 E g a a ha ha).2.2.2.1

theorem w059422 (w727006 : v074912.v602443 G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : w260337 g P T) (c : Fin P.n) :
    w854558 (G g) (P.x ∘ T) (P.x (T c)) ∧ w854558 (G (G g)) (P.x ∘ T) (P.x (T c))⁻¹ := by
  set E := w639059 P T hP.2.1
  have h : w854558 (G g) E.y (P.x (T c)) :=
    (w727006.1 E g (P.x 0) (P.x 0) (hP.2.2.1 0) (hP.2.2.1 0)).2.2.2.2.1 c
  exact ⟨h, w794293 w727006 E h⟩

theorem w140035 (hG : w767388 G) (w727006 : v074912.v602443 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : w260337 g P T) {e : ℕ} (he : e ≤ g) {a : P.K}
    (ha : w854558 g (P.x ∘ T) a) :
    w854558 (G (G (G g))) (P.x ∘ T) (a * (∏ c, (P.x (T c))⁻¹) ^ e) := by
  classical
  set E := w639059 P T hP.2.1
  let d : Option (Fin P.n × Fin e) → P.K := fun o => o.elim a fun p => (P.x (T p.1))⁻¹
  have w557112 : (Matrix.diagonal d).det = a * (∏ c, (P.x (T c))⁻¹) ^ e := by
    rw [Matrix.det_diagonal, Fintype.prod_option, Fintype.prod_prod_type, ← Finset.prod_pow]
    simp [d]
  have hg₁ : g ≤ G g := (hG.v269580 g).le
  have ha₁ : w854558 (G g) E.y a := w329409.w461013.w968506 ha hg₁
  have ha₂ : w854558 (G (G g)) E.y a := w329409.w461013.w968506 ha₁ (hG.v269580 _).le
  have w579418 : w854558 (G (G g)) E.y 0 := by
    simpa using (w727006.1 E (G g) a a ha₁ ha₁).2.2.2.2.2 0 (by simp)
  have hentry : ∀ i j, w854558 (G (G g)) E.y (Matrix.diagonal d i j) := by
    intro i j
    show w854558 (G (G g)) (P.x ∘ T) (Matrix.diagonal d i j)
    rw [Matrix.diagonal_apply]
    split_ifs
    · rcases i with _ | p
      · exact ha₂
      · exact (w059422 w727006 hP p.1).2
    · exact w579418
  have hcard : Fintype.card (Option (Fin P.n × Fin e)) ≤ G (G g) := by
    have hn := (v815322 hP).1
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have h₁ : P.n * e + 1 ≤ (g + 2) ^ 2 := by nlinarith
    have h₂ : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact h₁.trans (h₂.trans ((hG.2 g).trans (hG.v269580 _).le))
  rw [← w557112]
  exact (w727006.2.1 E (G (G g)) _).2 (Matrix.diagonal d) hcard hentry

end w439130.v875870.w604267.w713173

module
public import P.M72557

@[expose] public section

noncomputable section
namespace w439130.v875870.w182755
open w351061 NumberField Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328

private theorem w586498 {σ : Type} {g h : ℕ} {P : MvPolynomial σ ℤ} (hgh : g ≤ h) (hP : v992012 g P) :
    v992012 h P :=
  ⟨hP.1.trans hgh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ} (hgh : g ≤ h)
    (hx : w854558 g y x) : w854558 h y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498 hgh hb, hz⟩

theorem w590140 (E : w198150) {ι : Type} [Fintype ι] {w : ι → E.K} {g h : ℕ} (hgh : g ≤ h) (hw : E.w889322 g w) :
    E.w889322 h w :=
  ⟨hw.1.trans hgh, hw.2.1.trans hgh, fun l => w968506 hgh (hw.2.2 l)⟩

theorem w961805 {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : v294081 K F} {e e' : ℕ} (hee : e' ≤ e)
    (hz : w845992 e y z) : w845992 e' y z :=
  fun f hf => hz f (w968506 hee hf)

private theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) hij
  rw [Function.iterate_succ_apply']
  exact w424165 hG _

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) {n : ℕ} (hn : 1 ≤ n) :
    w854558 n y (0 : K) := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hn
  · simp [MvPolynomial.support_X, MvPolynomial.coeff_X, Nat.one_le_two_pow]

theorem w217800 {G : ℕ → ℕ} (hG : w767388 G) (hL : v074912.w353828 G) (E : w198150) (g : ℕ) {α : Type}
    [Fintype α] (a : α → E.K) (ha : E.w889322 g a) (c : ℚ) (hc : c = g.factorial ∨ c = (g.factorial : ℚ)⁻¹) :
    E.w889322 (G^[4] g) (fun i => a i * c) ∧ w854558 (G^[4] g) E.y (c : E.K) := by
  have hle : ∀ n, g ≤ G^[n] g := fun n => w496146 hG (Nat.zero_le n) g
  have w618006 : g.factorial ≤ G g :=
    calc g.factorial ≤ g ^ g := Nat.factorial_le_pow g
      _ ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have w417284 : 1 ≤ G g := (Nat.one_le_pow _ _ (by omega)).trans (hG.2 g)
  obtain ⟨k, hk⟩ : ∃ k : E.K, k = ((g.factorial : ℤ) : E.K) := ⟨_, rfl⟩
  have w053627 : w854558 (G^[2] g) E.y k := by
    rw [hk]
    exact (hL E (G g) 0 0 (w568469 E.y w417284) (w568469 E.y w417284)).2.2.2.2.2 _
      (by rw [Int.natAbs_natCast]; exact w618006.trans Nat.lt_two_pow_self.le)
  have hai : ∀ n i, w854558 (G^[n] g) E.y (a i) := fun n i => w968506 (hle n) (ha.2.2 i)
  have w629873 : w854558 (G^[3] g) E.y k⁻¹ := (hL E (G^[2] g) k k w053627 w053627).2.2.2.1
  have hcard : Fintype.card E.τ ≤ G^[4] g ∧ Fintype.card α ≤ G^[4] g :=
    ⟨ha.1.trans (hle 4), ha.2.1.trans (hle 4)⟩
  rcases hc with rfl | rfl
  · have w960916 : (((g.factorial : ℚ)) : E.K) = k := by simp [hk]
    simp only [w960916]
    have w341115 : G^[3] g ≤ G^[4] g := w496146           hG (by norm_num) g
    have w777271 : G^[2] g ≤ G^[4] g := w496146           hG (by norm_num) g
    exact ⟨⟨hcard.1, hcard.2, fun i => w968506            w341115
      ((hL E (G^[2] g) (a i) k (hai 2 i) w053627).2.1 : w854558 (G^[3] g) E.y (a i * k))⟩, w968506 w777271 w053627⟩
  · have w960916 : (((g.factorial : ℚ)⁻¹ : ℚ) : E.K) = k⁻¹ := by simp [hk]
    simp only [w960916]
    exact ⟨⟨hcard.1, hcard.2, fun i => (hL E (G^[3] g) (a i) k⁻¹  (hai 3 i) w629873).2.1⟩,
      w968506 (w496146 hG (i := 3) (j := 4)                       (by norm_num) g) w629873⟩

end w439130.v875870.w182755

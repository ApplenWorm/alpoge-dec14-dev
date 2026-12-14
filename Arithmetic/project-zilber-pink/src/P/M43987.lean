import P.M24368
import P.M92544
import P.M76154
set_option autoImplicit false
noncomputable section
namespace w581521.w632733.H.w339835
open Matrix W

section
variable {A A' κ κ' : Type} {X : Set A} {Y : Set A'} {π : A' → A}
theorem w148198 [Fintype κ] {B B' : ℝ} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} {a' : A' → ℂ} (h : v441415 X B k a b) (l : B ≤ B')
    (m : Set.MapsTo π Y X) (e : ∀ y ∈ Y, a' y = a (π y)) : v441415 Y B' k a' fun y => b (π y) :=
  let ⟨P, p, q, r, s⟩ := h
  ⟨P, p, q, fun y u => e y u ▸ r _ (m u), fun σ x t z => (s σ x t z).trans (by gcongr)⟩
theorem w182771 [Fintype κ] {B B' : ℝ} {k : ℕ} {a a' : A → ℂ} {b : A → κ → ℂ} (h : v441415 X B k a b) (l : B ≤ B')
    (e : ∀ y ∈ X, a' y = a y) : v441415 X B' k a' b := w148198 (π := id) h l (Set.mapsTo_id _) e
theorem w431470 {a : A → κ → ℂ} {b : A → κ' → ℂ} {ν : ℕ} (h : w129986 X a b ν) (m : Set.MapsTo π Y X) (s : Set.SurjOn π Y X) :
    w129986 Y (fun y => a (π y)) (fun y => b (π y)) ν := by
  refine ⟨fun k P u v => Submodule.span_mono (fun Q w => ?_) (h.1 k P u fun x z => ?_), fun y u v => h.2 _ (m u) fun x z => ⟨z, ?_⟩⟩
  · exact ⟨w.1, w.2.1, fun y z => w.2.2 _ (m z)⟩
  · obtain ⟨y, u, rfl⟩ := s z
    exact v y u
  · obtain ⟨x, t, rfl⟩ := s z
    rintro _ ⟨k, P, c, d, rfl⟩
    exact (v t).2 _ ⟨k, P, c, d, rfl⟩
end
theorem w531089 {m n : ℕ} {α : Matrix (Fin m) (Fin n) ℚ} {α' : Matrix (Fin n) (Fin m) ℚ} (h : α * α' = 1) (y : w295602 m ℝ) :
    w039537 α (w039537 α' y) = y := by
  rw [w039537, w039537, mulVec_mulVec, show α.map Rat.cast * α'.map Rat.cast = (α * α').map Rat.cast from
    (Matrix.map_mul (f := Rat.castHom ℝ)).symm, h, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
theorem w175453 (jac : w412175) {D D' : w063846} {α N β β'} (h : D'.v463352 D α) (d : ∀ i k, (α i k).den ∣ N) (w314287 : 0 < N) (b : w053045 D β) (b' : w053045 D' β') :
    ∃ J, w062698 D D' β β' (w039537 α) J (N ^ 2 * (w825663 D'.L ℤ).det.natAbs) := by
  obtain ⟨s, e, J, w630743, w367541, w030712, w437510⟩ := jac D D' α N β β' h d w314287 b b'
  refine ⟨fun y => (J y).det, ⟨h.2.2.2, s⟩, ⟨w630743, w367541, fun f u => (w030712 f u).1⟩, ⟨e, fun s u y m => ?_⟩, fun M k f u => mul_assoc M _ _ ▸ w437510 M k f u⟩
  refine .trans ?_ (w542078 e (s (w039537 α y)) (fun j i => v592540 D (β i) (s · j) (w039537 α y)) (J y))
  simp only [v778588, fun j => (w030712 _ (u j)).2 y m]

theorem w177947 {D D' : w063846} {β β' π π' J J' L L' r M w Δ} {z' : _ → Fin r → ℂ} (t : w062698 D D' β β' π J L) (t' : w062698 D' D β' β π' J' L')
    (i : ∀ y, π' (π y) = y) (e' : v200799 D' M w z' Δ) (b : w053045 D' β') : ∀ y ∈ D'.X, J y * J' (π y) = 1 := fun y u => by
  obtain ⟨I, n⟩ := e'.w729444 β' b y u
  obtain ⟨g, w247127⟩ := t.wr
  obtain ⟨g', w187560⟩ := t'.wr
  have := (w247127 _ (fun j => t'.w499379.2.2 _ (e'.w357546 (I (j.cast (congrArg (· + 1) g')))).1.1) y u).trans (congrArg (J y * ·)
    (w187560 (fun x => z' x ∘ I) (fun j => (e'.w357546 (I j)).1.1) _ (t.on.1 u)))
  simp only [i] at this
  exact mul_right_cancel₀ n (by rw [one_mul, mul_assoc]; exact this.symm)
theorem w786551 {D D' : w063846} {α N} (i : D'.v463352 D α) (d : ∀ i k, (α i k).den ∣ N) (p : 0 < N ^ 2 * (w825663 D'.L ℤ).det.natAbs) :
    ∃ α', D.v463352 D' α' ∧ (∀ i k, (α' i k).den ∣ N ^ 2 * (w825663 D'.L ℤ).det.natAbs) ∧ α * α' = 1 ∧ α' * α = 1 := by
  obtain ⟨α', ⟨-, hm⟩, ⟨w674330, w399631⟩, x, x', _, A', -, u, v⟩ := w816339.w249320 i d
  refine ⟨α', ⟨le_antisymm (rank_le_width _) (by simpa [w674330] using rank_mul_le_right α α'), i.2.1.symm, hm⟩,
    fun i k => v745907 (congrFun (congrFun u i) k) p ?_, w674330, w399631⟩
  rw [v]
  exact dvd_mul_left _ _
theorem w293136 {A κ κ' : Type} [Fintype κ] [Fintype κ'] {Y : Set A} {B B₁ B₂ : ℝ} {w w' : ℕ} {d d' l l' ρ : ℂ} {J J' : A → ℂ}
    {a : A → κ → ℂ} {b : A → κ' → ℂ} (h : ∀ j, v441415 Y B₁ w (fun y => d * (l' ^ w / l ^ w' * (J y ^ w * a y j) ^ w')) b)
    (h' : ∀ j, v441415 Y B₂ w' (fun y => d' * (l ^ w' / l' ^ w * (J' y ^ w' * b y j) ^ w)) a) (hd : w134706 B₁ d) (hd' : w134706 B₂ d')
    (le : B₁ + B₂ ≤ B) (w702372 : l ≠ 0) (w796452 : l' ≠ 0) (hρ : ρ ^ w' = l' ^ w / l ^ w') (one : ∀ y ∈ Y, J y * J' y = 1) :
    v033979 Y B (d * d') w' w (fun y => (ρ * J y ^ w) • a y) b := by
  refine ⟨fun j => w182771 (K.w306053 (h j) hd') le fun y _ => ?_,
    fun j => w182771 ((w703024.w255593 _ _ _ Y _ 0 w' 1 _ a b one_pos (K.w306053 (h' j) hd)).2.2.2.2 fun y => ρ * J y ^ w)
      ((add_comm B₂ B₁).trans_le le) fun y u => ?_⟩
  · simp only [← hρ, Pi.smul_apply, smul_eq_mul]
    ring
  · have := left_ne_zero_of_mul_eq_one (one y u)
    simp only [mul_pow, hρ, eq_inv_of_mul_eq_one_right (one y u), ← pow_mul, mul_comm w w', inv_pow]
    field_simp
theorem w713040 {B B₁ B₂ : ℝ} {d d' : ℂ} (hd : w134706 B₁ d) (hd' : w134706 B₂ d') (le : B₁ + B₂ ≤ B) : w134706 B (d * d') := ⟨hd.1.mul hd'.1, fun σ => by
  rw [map_mul, norm_mul]
  exact (mul_le_mul (hd.2 σ) (hd'.2 σ) (norm_nonneg _) (Real.exp_nonneg _)).trans ((Real.exp_add _ _).ge.trans (Real.exp_le_exp.2 le))⟩
theorem w006725 {Δ N ν k k' : ℕ} (c : ℕ) {B : ℝ} (b : 0 ≤ B) (w314287 : 0 < N) (w095620 : 0 < ν) (w450000 : 0 < k) (w805103 : 0 < k') (q : k ≤ Δ) (q' : k' ≤ Δ) :
    (Δ + B + Real.log ((N ^ 2 * k' : ℕ) * ν) + 2) ^ c + (Δ + B + Real.log (((N ^ 2 * k') ^ 2 * k : ℕ) * ν) + 2) ^ c ≤
      (Δ + B + Real.log (N * ν) + 2) ^ (3 * c + 1) := by
  have n1 := v952775 (c := c) b w314287 w095620 (mul_pos (pow_pos w314287 2) w805103) (Nat.mul_le_mul (Nat.pow_le_pow_right w314287 (by norm_num))
    (q'.trans (Nat.le_self_pow three_ne_zero _)))
  have w570428 := v952775 (c := c) (Δ := Δ) b w314287 w095620 (mul_pos (pow_pos (mul_pos (pow_pos w314287 2) w805103) 2) w450000)
    ((Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ q') 2) q).trans_eq (by ring))
  linarith

theorem v769418 : w466297 := by
  intro _ jac w755921 n
  obtain ⟨c, H⟩ := w755921 n
  refine ⟨3 * c + 1, fun D D' r r' M M' w w' z z' Δ β β' lam w952561 B N ν l m m' k k' b w314287 w095620 e e' a a' => ?_⟩
  by_cases l' : D'.n ≤ n
  swap
  · refine ⟨1, one_ne_zero, ⟨isIntegral_one, fun σ => ?_⟩, fun α h => (l' (h.2.1.trans_le l)).elim⟩
    rw [map_one, norm_one, ← Nat.cast_mul]
    exact Real.one_le_exp (by have := Real.log_natCast_nonneg (N * ν); positivity)
  have w450000 : ∀ D : w063846, 0 < (w825663 D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.w084195 (R := ℚ) D.mem)))
  have w097175 : ∀ {D : w063846} {r M w} {z : _ → Fin r → ℂ} {β lam}, w156585 D M w z β lam ((Δ + 2) ^ (3 * c + 1)) B →
      w156585 D M w z β lam ((Δ + 2) ^ c) B := fun ⟨a, b, S, s, t⟩ =>
    ⟨a, b, S, ⟨s.1, fun k q => s.2 k (q.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩, t⟩
  have L1 := mul_pos (pow_pos w314287 2) (w450000 D')
  have le := w006725 c b w314287 w095620 (w450000 D) (w450000 D') (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k))
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k'))
  obtain ⟨d, d0, hd, h⟩ := H D D' r r' M M' w w' z z' Δ β β' lam w952561 B _ ν l l' m m' b L1 w095620 e e' (w097175 a) (w097175 a')
  obtain ⟨d', w761428, hd', h'⟩ := H D' D r' r M' M w' w z' z Δ β' β w952561 lam B _ ν l' l m' m b (mul_pos (pow_pos L1 2) (w450000 D)) w095620 e' e
    (w097175 a') (w097175 a)
  refine ⟨d * d', mul_ne_zero d0 w761428, w713040 hd hd' le, fun α i w807418 c1 c2 => ?_⟩
  obtain ⟨α', i', w573091, w674330, w399631⟩ := w786551 i w807418 L1
  obtain ⟨J, t⟩ := w175453 jac i w807418 w314287 a.1 a'.1
  obtain ⟨J', t'⟩ := w175453 jac i' w573091 L1 a'.1 a.1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (w952561 ^ w / lam ^ w') e'.pos.2.2.2.1
  have w915672 := w431470 c2 t'.on.1 t'.on.2
  simp only [w531089 w674330] at w915672
  obtain ⟨φ, f, g⟩ := t.w499379.2.1
  exact ⟨fun y => ρ * J y ^ w, ⟨fun x => ρ * φ x ^ w, (f.pow w).const_mul ρ, fun y u => congrArg (ρ * · ^ w) (g y u)⟩,
    w293136 (J' := fun y => J' (w039537 α y)) (h _ J t c1) (fun j => w148198 (h' _ J' t' w915672 j) le_rfl t.on.1 fun y _ => by rw [w531089 w399631])
      hd hd' le a.2.1 a'.2.1 hρ (w177947 t t' (w531089 w399631) e' a'.1)⟩

end w581521.w632733.H.w339835

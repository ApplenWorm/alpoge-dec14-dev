import P.M66530
import P.M34072
import P.M57956
import P.M22545
import P.M70020

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w234091.w475849
open Matrix w581521.L w581521.w063846
open w581521.v286093 (w680328)
open w230523 (w277309)
attribute [local irreducible] w399838.A w299695.E
variable {n : ℕ} {U V W : w508236 n} {X Y : ℕ}
theorem w070517 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (l : n ≤ w608293) : ∃ c ≤ w399838.A 3 w608293, ∀ (W : w508236 n) X, v468098 W X → w591806 W ((X + 2) ^ c) := by
  obtain ⟨c, c1, H⟩ := w230523.Z.w267543 (Fin n) w608293 w774495 (by simpa)
  refine ⟨c, w399838.w651187.v663444 w774495 c1, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : w427199 n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (w684624 s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ w230523.w065835 _ from fun _ => w230523.Z.w418647 (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (w277309 z) (w684624 s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩
theorem w401268 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (l : n ≤ w608293) : ∃ c ≤ w399838.A 3 w608293, ∀ (V : w508236 n) X, w591806 V X → v468098 V ((X + 2) ^ c) := by
  obtain ⟨c, c1, H⟩ := w070517 w774495 l
  refine ⟨c, c1, fun V X h => ?_⟩
  have m : ∀ w, w ∈ ⨅ x ∈ V, v580090 x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | w684624 a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (v777704 (W := v580090 w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (w684624 a ∈ ⨅ x ∈ V, v580090 x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (v777704 (W := v580090 x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))
theorem w780111 {D : w063846} {C : ℕ} (h : w399838.w693945.w117227 D C) (a : w295602 D.n ℤ) (X : ℕ) (b : ∀ i, |a i| ≤ X) (i j) : |ad D.L ℤ a i j| ≤ (D.n * (X * C) : ℕ) := by
  rw [ad, Matrix.sum_apply]
  exact w236842 b fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h.2 l i j))
theorem w275838 {C : ℕ} (w774495 : w399838.w524132 C) {D : w063846} (s : w399838.w693945.w117227 D C) : ∃ c ≤ w399838.A 3 C, ∀ U X y, w591806 U X → D.w496948 U y →
    ∃ N ≤ (D.n * (X * C) + 2) ^ c * (w825663 D.L ℤ).det.natAbs ^ 2, D.v699124 U N := by
  have hC := w780111 s
  obtain ⟨c, c1, H⟩ := w230523.Z.w267543 (Fin D.n) C w774495 (by simpa using s.1)
  refine ⟨c, w399838.w651187.v663444 w774495 c1, fun U X y h o => ?_⟩
  obtain ⟨N, ⟨w314287, d⟩, b⟩ := (H (U.map (w447472 D.L ℚ)) (D.n * (X * C) : ℕ) (Nat.cast_nonneg _) (Submodule.map_le_iff_le_comap.2
    (v777704 h fun a m b => Submodule.subset_span ⟨⟨_, m, rfl⟩, _, w773200 a, fun i j => by exact_mod_cast hC a X b i j⟩))).2 (by
      rintro _ ⟨w, m, rfl⟩ k
      rw [v286093.w458269 o m fun a q => (w891079 _ _).trans (k _ ⟨a, q, rfl⟩), map_zero])
  have w450000 : ((w825663 D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (w084195 (R := ℚ) D.mem)
  refine ⟨N * _, Nat.mul_le_mul_right _ (by exact_mod_cast b),
    mul_pos w314287 (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 w450000)) 2), fun a => ?_⟩
  obtain ⟨B, ⟨w, m, e⟩, k⟩ := d (ad D.L ℤ a)
  have e1 : w684624 (fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) = w277309 (w825663 D.L ℤ) *ᵥ w := funext fun i => by
    have := w891079 (L := D.L) (w684624 (Pi.single i 1)) w
    rw [w773200, w945512 w, e, w230523.Z.w023601, show w684624 (Pi.single i 1) = Pi.single i 1 from funext fun j => by
      simp [w684624, Pi.single_apply], single_one_dotProduct] at this
    exact this.symm
  have e2 : w684624 (((w825663 D.L ℤ).det • (w825663 D.L ℤ).adjugate) *ᵥ fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) =
      ((w825663 D.L ℤ).det : ℚ) ^ 2 • w := by
    have := congrArg (Int.castRingHom ℚ).mapMatrix (smul_mul_assoc (w825663 D.L ℤ).det (w825663 D.L ℤ).adjugate (w825663 D.L ℤ))
    rw [adjugate_mul, map_mul, map_zsmul _ _ (_ • 1), map_zsmul _ _ 1, map_one] at this
    rw [w680328, e1, mulVec_mulVec]
    refine (congrArg (· *ᵥ w) this).trans ?_
    simp only [smul_mulVec, one_mulVec, pow_two, mul_smul, Int.cast_smul_eq_zsmul]
  refine ⟨_, e2 ▸ U.smul_mem _ m, fun x q => ?_⟩
  have := k _ ⟨x, q, rfl⟩
  rw [← w773200, ← e, w945512, ← map_smul, ← map_sub, ← w945512, ← w945512, ← w891079] at this
  rw [e2, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm, mul_smul, ← smul_sub, smul_dotProduct,
    this, smul_zero]
theorem w409511 : w399838.w651187.w349564 := fun D e w774495 s => by
  obtain ⟨a, _, ha⟩ := w070517 w774495 s.1
  obtain ⟨b, _, hb⟩ := w401268 w774495 s.1
  have he := w780111 s
  obtain ⟨g, _, hd⟩ := w275838 w774495 s
  have := s.1
  have := w399838.w693945.w957665 w774495 s
  have : e ≤ e := le_rfl
  have H : ∀ X, (D.n * (X * e) + 2) ^ g * (w825663 D.L ℤ).det.natAbs ^ 2 + ((X + 2) ^ b + 2) ^ a +
    (D.n * ((X + 2) ^ b * (D.n * (X * e))) + 2) ^ a ≤ (X + 2) ^ w399838.A 30 e := fun X => by repeat' first | exact w399838.w651187.v451973 w774495 | exact w399838.w651187.v083616 (w399838.w693945.v381367 ‹_›) | exact w399838.w651187.v083616 (w399838.w693945.up ‹_›) | exact w399838.w651187.v083616 (w399838.w693945.w220534 w774495 (by decide)) | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w651187.w342685 w774495 | apply w399838.w651187.w693447 w774495 | apply w399838.w651187.v729306 w774495 | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495
  refine ⟨_, le_rfl, fun U X h => ⟨fun y o => (hd U X y h o).imp fun N k => ⟨by have := H X; omega, k.2⟩, fun V h' => ?_⟩⟩
  obtain ⟨S, s1, s2⟩ := hb U X h
  obtain ⟨T, t1, t2⟩ := hb V X h'
  refine ⟨mono (ha _ ((X + 2) ^ b) ⟨S ∪ T, fun s m => m.elim (s1 s) (t1 s), fun x => ?_⟩) (by have := H X; omega),
    mono (ha _ (D.n * ((X + 2) ^ b * (D.n * (X * e)))) ⟨Set.image2 (fun s a => s ᵥ* ad D.L ℤ a) T
      {a | w684624 a ∈ U ∧ ∀ i, |a i| ≤ X}, ?_, fun z => ?_⟩) (by have := H X; omega)⟩
  · rw [Submodule.mem_inf, s2, t2, Set.forall_mem_union]
  · rintro _ ⟨s, m, a, q, rfl⟩ i
    exact w236842 (t1 s m) fun l => he a X q.2 l i
  · have : ∀ s a, z ⬝ᵥ w684624 (s ᵥ* ad D.L ℤ a) = (ad D.L ℚ (w684624 a) *ᵥ z) ⬝ᵥ w684624 s := fun s a => by
      rw [← mulVec_transpose, w680328, dotProduct_mulVec, ← mulVec_transpose, w773200]
      rfl
    simp only [w215466, Set.forall_mem_image2, this]
    refine ⟨fun k s m a q => (t2 _).1 (k _ q.1) s m, fun k x q => ?_⟩
    rw [w605519]
    exact neg_mem (v777704 (W := V.comap (ad D.L ℚ z).mulVecLin) h (fun a p r => by
      rw [Submodule.mem_comap, mulVecLin_apply, w605519]; exact neg_mem ((t2 _).2 fun s m => k s m a ⟨p, r⟩)) q)
end w581521.w234091.w475849
namespace w581521.w234091.w006108
open Matrix w581521.L w581521.w063846 w581521.w234091.w475849
open w581521.v286093 (w680328 w928618)
open w810138 (w163463)
open w810138.w645496.T (w798397 v908891 v252668 v655071)
attribute [local irreducible] w399838.A w299695.E
variable {n : ℕ} {D : w063846} {U W : w508236 D.n} {x y w z : w295602 D.n ℝ} {N : ℕ} {v : w427199 D.n ℤ} {t : w295602 D.n ℤ} {γ : w473129 D.n}
def w071136 (D : w063846) (P P' : w473129 D.n) (c : ℝ) := w399838.w693945.w236842 fun h : w175482 ∧ 0 < c => h.1 D P P' c h.2
def w739753 (D : w063846) (P : w473129 D.n) (c : ℝ) := w399838.w693945.w236842 fun h : w112019 ∧ 0 < c => h.1 D P c h.2
theorem w249651 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {P P' : w473129 D.n} {c : ℝ} (hc : 0 < c) (_ : D.n ≤ w608293) (l : c⁻¹ ≤ w608293) (s : w399838.w421579 w608293 P) (s' : w399838.w421579 w608293 P') {b : ℕ}
    (u : w399838.A 12 w608293 ≤ b) : w071136 D P P' c b := by
  obtain ⟨C, c1, H⟩ := w810138.w645496.T.w597324 (κ := Fin D.n) w810138.w650836 hc (w399838.w693945.w641148 w774495 (j := 1)) (by simpa using w399838.w693945.ad w774495 (j := 0) (w399838.w693945.v381367 ‹_›) (w399838.w693945.v381367 ‹_›))
    (l.trans (Nat.cast_le.2 (w399838.w693945.v381367 le_rfl)))
  have hp : ∀ q : Fin D.n × Fin D.n, |(P'.1 q.1 q.2 : ℝ)| ≤ w608293 := fun q => by exact_mod_cast (s' _ _).1
  have hp' : ∀ q : Fin D.n × Fin D.n, |(P⁻¹.1 q.1 q.2 : ℝ)| ≤ w608293 := fun q => by exact_mod_cast (s _ _).2
  have := (w399838.w651187.v663444 (w399838.w693945.w641148 w774495 (j := 1)) (j := 5) le_rfl).trans_eq w399838.w693945.w400815
  have : w608293 ≤ w608293 := le_rfl
  have k : D.n * (D.n * (w608293 * (w299695.E 5 (w399838.A 1 w608293) * 2)) * w608293) ≤ w399838.A 12 w608293 := by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
  rintro x x' A B ν ⟨hx, χ, w⟩ ⟨hx', χ', w'⟩ e n0 t i j
  have b' := H _ _ χ χ' (P'⁻¹.1 * A * P.1) (P⁻¹.1 * B * P'.1) (2 * ν) w w' (by positivity) (by
    have c : ∀ (γ : w473129 D.n) (Z : w427199 D.n ℝ), w163463 γ.1 * (w163463 γ⁻¹.1 * Z) = Z := fun γ Z => by
      rw [← mul_assoc, show w163463 γ.1 * w163463 γ⁻¹.1 = 1 from (w619373 γ).1, one_mul]
    change (w163463 P.1)ᵀ * _ * w163463 P.1 * _ = ((w163463 P'.1)ᵀ * _ * w163463 P'.1 * _)ᵀ
    simp only [w798397, mul_assoc, c]
    simp only [transpose_mul, transpose_transpose, w419095 hx', mul_assoc]
    rw [← mul_assoc (D.w569409 x), ← e, mul_assoc]) (by
    rw [← w798397, w812610, ← mul_assoc, trace_mul_comm]
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    linarith)
  have := w954770 (B := P⁻¹.1) (w954770 (A := P'.1) (fun i j => hp (i, j)) b') (fun i j => hp' (i, j)) i j
  rw [show P'.1 * (P'⁻¹.1 * A * P.1) * P⁻¹.1 = A by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]] at this
  refine this.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (k.trans u)) n0.le))
  rw [Fintype.card_fin]
  push_cast
  refine le_of_le_of_eq (b := D.n * (D.n * (w608293 * (w299695.E 5 (w399838.A 1 w608293) * (2 * ν))) * w608293)) (by gcongr) (by ring)
theorem w431768 {P : w473129 D.n} {c : ℝ} {C : ℕ} (H : w739753 D P c C) : ∀ U y N, D.v035323 P c y → D.w496948 U y → D.v699124 U N →
    w591806 U (C * N ^ 2) ∧ ∃ v, D.v547096 U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  intro U y N r o d
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' : ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := fun i j => (b i j).trans_eq (by push_cast; rfl)
  refine ⟨w487574 ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i
theorem w181384 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (w599009 : F.w997614) (w883369 : w792789) (s : w399838.w693945.w117227 D w608293) {P P' : w473129 D.n} {c : ℝ}
    (h1 : w739753 D P c w608293) (h2 : w739753 D P' c w608293) (h3 : w071136 D P P' c w608293) (h4 : w071136 D P' P' c w608293) : w399838.w651187.w614822 D P P' c (w399838.A 50 w608293) := by
  obtain ⟨a, _, ha⟩ := w409511 D w608293 w774495 s
  replace h1 := w431768 h1
  replace h2 := w431768 h2
  have := s.1
  have : w608293 ≤ w608293 := le_rfl
  have : ⌈(w608293 : ℝ)⌉₊ ≤ w608293 := (Nat.ceil_natCast w608293).le
  have : Fintype.card (Fin 3 × Fin D.n × Fin D.n) ≤ w399838.A 2 w608293 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
  have hk : ∀ X, (2 * (w608293 * X ^ 2 + ⌈(w608293 : ℝ)⌉₊ * (X + 1) + ⌈(w608293 : ℝ)⌉₊ * (D.n * (((w608293 * X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n) ≤ (X + 2) ^ w399838.A 50 w608293 := fun X => by repeat' first | exact w399838.w651187.v451973 w774495 | exact w399838.w651187.v083616 (w399838.w693945.v381367 ‹_›) | exact w399838.w651187.v083616 (w399838.w693945.up ‹_›) | exact w399838.w651187.v083616 (w399838.w693945.w220534 w774495 (by decide)) | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w651187.w342685 w774495 | apply w399838.w651187.w693447 w774495 | apply w399838.w651187.v729306 w774495 | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495
  intro y U X Y r w109547 d
  obtain ⟨-, -, ⟨u, hu, hz⟩, w138154, -⟩ := w924829 D U y w109547.1
  obtain ⟨N, nb, w833574⟩ := (ha (D.w481399 U) _ ((ha U _ (h1 U y X r w109547.1 d).1).2 ⊥ (show (⊥ : w508236 D.n) ≤ _ from bot_le)).2).1 y w138154
  obtain ⟨v, w165243⟩ := ((w924829 D _ y w138154).2.1 N).1 w833574
  obtain ⟨S, S1, w649985⟩ := v655071 (w608293 * X ^ 2 + ⌈(w608293 : ℝ)⌉₊ * (Y + 1) + ⌈(w608293 : ℝ)⌉₊ * (D.n * N ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : w295602 D.n ℝ) => ∃ V t, D.w496948 V p ∧ D.v547096 V X (of fun i j => d (0, i, j)) ∧
      w290982 D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (N : ℝ) • p - w163463 (of fun i j => d (2, i, j)) *ᵥ y ∈ w398963 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, w560602, w531508⟩ ⟨V', t', w747348, w583709, w462446, w810668, w623347⟩
    obtain rfl := le_antisymm (w487574 a2 a1 fun _ => (w583709.2 _).1) (w487574 w583709 w747348 fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (w304938 D.mem
      (by rw [w773200, w773200, w560602, w810668] : ad D.L ℚ (w684624 t) = ad D.L ℚ (w684624 t'))) i)
    refine w224287 w497427 w747348 ⟨a1.1, ((w398963 V).smul_mem_iff (v918797 w165243).ne').1 ?_⟩ a3 w462446
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem w531508 w623347)
  refine ⟨S, S1.trans (le_trans ?_ (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  · have := X.le_add_right Y
    have := Y.le_add_left X
    have : N ≤ ((w608293 * (X + Y) ^ 2 + 2) ^ a + 2) ^ a := nb.trans (by gcongr)
    gcongr
  have g := (((lv D 3).1 γ).1 hγ).1
  have w148394 := ((w497427 D U y w109547.1).1 x m).1
  have o' := (v286093.v159054 lv w599009 g w148394).1
  obtain ⟨-, v', w133115, w747348⟩ := h2 _ _ X r' o' (v286093.w497516 g d)
  have p' := w921872 g pi
  have w583709 := h4 _ _ _ _ (Y + 1 : ℕ) r' r' (w313531 (v505063 p')) (by positivity) (by
    have : (γ.1 *ᵥ t) ⬝ᵥ w825663 D.L ℤ *ᵥ γ.1 *ᵥ t = v027078 D t t := by
      conv_rhs => rw [v027078, ← w924887 g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rfl
    rw [neg_mul, trace_neg, ← w891079, this]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have w462446 := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * N ^ 2 + 1 : ℕ) r r' (by
    rw [w798397, w798397, transpose_mul, mul_assoc, w713683 g, ← mul_assoc, w182631 w165243 (w924829 D U x w148394).2.2.2.1, ← mul_assoc]
    refine congrArg (· * _) (w307637 fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, w928618, w928618, v286093.w344376 w138154 m.2 (v527400 w165243 b)]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact w682313 w165243 w138154)
  refine w649985 (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', w133115, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(w747348 i j).trans (Nat.cast_le.2 (by omega)), (v276023 (w583709 i j)).trans (Nat.cast_le.2 (by omega)),
      (v276023 (w462446 i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := w042049 w165243 w138154 hz
    rw [mulVec_sub, v253188 w138154 (v527400 w165243 u) fun z k => (v638756 w165243 u k).trans (mul_eq_zero_of_right _
      (((w883369 D).2 y w109547.1.1).2.2 U ((w485162 D U y).2 w109547).2.1 u hu z k)), sub_zero] at e
    change (N : ℝ) • w163463 γ.1 *ᵥ x - w163463 (γ.1 * v) *ᵥ y ∈ _
    rw [w798397, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add]
    exact v286093.w035153 (Submodule.smul_mem _ _ (add_mem m.2 hu))
theorem w989397 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (lv : F.w249175) (w497427 : F.w973823) (w599009 : F.w997614) (w874698 : v206540) (s : w399838.w693945.w117227 D w608293) (w293067 : w399838.w764516.w199725 D w608293) : w399838.w651187.w621393 D (w399838.A 50 w608293) := by
  obtain ⟨c, PP, ⟨hc, R⟩, -, h1⟩ := w293067
  obtain ⟨a, _, ha⟩ := w409511 D w608293 w774495 s
  have : w608293 ≤ w608293 := le_rfl
  have hk : ∀ X, (((w608293 * X ^ 2 + 2) ^ a + w608293 * X ^ 2 + 2) ^ a + w608293 * X ^ 2 + 2) ^ a ≤ (X + 2) ^ w399838.A 50 w608293 := fun X => by repeat' first | exact w399838.w651187.v451973 w774495 | exact w399838.w651187.v083616 (w399838.w693945.v381367 ‹_›) | exact w399838.w651187.v083616 (w399838.w693945.up ‹_›) | exact w399838.w651187.v083616 (w399838.w693945.w220534 w774495 (by decide)) | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w651187.w342685 w774495 | apply w399838.w651187.w693447 w774495 | apply w399838.w651187.v729306 w774495 | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495
  intro U y x X N₁ o hm m d w040329
  obtain ⟨γ, hγ, P, hP, r⟩ := R x m.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (v286093.v159054 lv w599009 g ((w497427 D U y o).1 x m).1).1
  have e := (w599009 D D _ U y ((lv D 1).2 γ g) o).2.2.2.1
  rw [v286093.w555126] at e
  obtain ⟨V, a1, a2, d'⟩ := (((w874698 D).2 x m.1).2 N₁ w040329).1 γ hγ
  obtain ⟨w747348, w583709⟩ := v620471 o' (v286093.w688049 g o.1) (e ▸ Submodule.map_mono hm) ((v286093.v159054 lv w599009 g o).2.1.le ⟨x, m, rfl⟩).2 a1 a2
  have s1 := mono (Y := w608293 * (X + N₁) ^ 2) (w431768 (h1 P hP).1 _ _ X r o' (v286093.w497516 g d)).1 (by gcongr; omega)
  have s2 := mono (Y := w608293 * (X + N₁) ^ 2) (w431768 (h1 P hP).1 _ _ N₁ r (w115923 a1) d').1 (by gcongr; omega)
  obtain ⟨N, nb, w807418⟩ := (ha _ _ (v479243 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ (mono s2 (Nat.le_add_left _ _))).2 _
    (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))).1 (Nat.le_add_right _ _)))).1 _ (w115923 w747348)
  have := (((w874698 D).2 _ w747348.1).2 N ⟨_, w747348, w583709, w807418⟩).1 γ⁻¹ (inv_mem hγ)
  rw [← v286093.w963817, inv_mul_cancel, v286093.v834731] at this
  exact ⟨N, this, nb.trans (hk _)⟩
theorem w583579 (w924829 : F.w311857) : w399838.w651187.w058167 := fun F g re D R b s u => by
  classical
  have s' := w399838.w651187.w899648 s (w399838.w651187.w963061 g R)
  have w774495 := s'.1
  have p : (0 : ℝ) < F R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) w774495)
  have := s'.2.1.1
  have : F R ≤ F R := le_rfl
  obtain ⟨S, S1, w649985⟩ := v655071 (F R) (fun (d : Fin D.n × Fin D.n → ℤ) (P : w473129 D.n) => P.1 = of fun i j => d (i, j))
    fun d p q a b => Units.ext (a.trans b.symm)
  refine ⟨1 / F R, S.filter (w399838.w421579 (F R)), ⟨one_div_pos.2 p, fun y m => ?_⟩, ((Finset.card_filter_le _ _).trans S1).trans
    ((w399838.w651187.v651521 g (i := 1) (j := 9) (by simp only [Fintype.card_prod, Fintype.card_fin, Function.iterate_one]; exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)).trans u),
    fun P a => ⟨fun U y N r o d => ?_, fun P' a' => w249651 w774495 (one_div_pos.2 p) ‹_› (by rw [one_div, inv_inv])
      (Finset.mem_filter.1 a).2 (Finset.mem_filter.1 a').2 ((w399838.w651187.v651521 g (i := 1) le_rfl).trans u)⟩⟩
  · obtain ⟨γ, a, P, k, r⟩ := (re D R s).1 y m
    exact ⟨γ, a, P, Finset.mem_filter.2 ⟨w649985 (fun q => P.1 q.1 q.2) P (fun q => by exact_mod_cast (k _ _).1) rfl, k⟩, r⟩
  · obtain ⟨v, w165243⟩ := ((w924829 D U y o).2.1 N).1 d
    refine ⟨v, fun i j => ?_, w165243.2⟩
    have := ((re D _ s').2.1 U y N v ⟨P, (Finset.mem_filter.1 a).2, r⟩ o w165243 i j).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((w399838.w651187.v651521 g (i := 2) (j := 0) (w399838.w693945.v381367 le_rfl)).trans u)) (sq_nonneg _))
    exact_mod_cast this
theorem w931789 {b : ℕ} (h : w399838.w764516.w199725 D b) : w399838.w693945.w051129 D b := fun x m => by
  obtain ⟨c, PP, ⟨-, R⟩, -, h⟩ := h
  obtain ⟨γ, a, P, k, r⟩ := R x m
  exact ⟨γ, a, fun U N o d => (w431768 (h P k).1 U _ N r o d).2⟩
end w581521.w234091.w006108

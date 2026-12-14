import P.M58596
import P.M57893
import P.M26824
import P.M57996

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w475849
open Matrix w581521.L w581521.w063846
open w581521.v286093 (w680328)
open w230523 (w277309)
variable {n : ℕ} {U V W : w508236 n} {X Y : ℕ}

theorem v024928 (p : Polynomial ℕ) : ∃ c, ∀ x, p.eval x ≤ (x + 2) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun x => ?_⟩
    have := (ha x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have := (hb x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [Polynomial.eval_add, pow_succ, mul_add]
    omega
  | monomial k a =>
    refine ⟨a + k, fun x => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (by omega) k)

theorem mono (h : w591806 U X) (l : X ≤ Y) : w591806 U Y := le_trans h (Submodule.span_mono
  fun _ ⟨m, a, e, b⟩ => ⟨m, a, e, fun i => (b i).trans (Int.ofNat_le.2 l)⟩)
theorem v479243 (h : w591806 U X) (k : w591806 V X) : w591806 (U ⊔ V) X :=
  sup_le (le_trans h (Submodule.span_mono fun _ m => ⟨Submodule.mem_sup_left m.1, m.2⟩))
    (le_trans k (Submodule.span_mono fun _ m => ⟨Submodule.mem_sup_right m.1, m.2⟩))
theorem v777704 (h : w591806 U X) (k : ∀ a, w684624 a ∈ U → (∀ i, |a i| ≤ X) → w684624 a ∈ W) : U ≤ W :=
  le_trans h (Submodule.span_le.2 (by rintro _ ⟨m, a, rfl, b⟩; exact k a m b))
theorem w236842 {f g : Fin n → ℤ} {a b : ℕ} (hf : ∀ i, |f i| ≤ a) (hg : ∀ i, |g i| ≤ b) : |∑ i, f i * g i| ≤ (n * (a * b) : ℕ) := by
  have := w230523.Z.w035924 (f := f) (g := g) (a := a) (b := b) (fun i => by exact_mod_cast hf i) fun i => by exact_mod_cast hg i
  rw [Fintype.card_fin] at this
  exact_mod_cast this

def v468098 (U : w508236 n) (X : ℕ) : Prop := ∃ S : Set (w295602 n ℤ), (∀ s ∈ S, ∀ i, |s i| ≤ X) ∧ ∀ x, x ∈ U ↔ ∀ s ∈ S, x ⬝ᵥ w684624 s = 0
theorem v569334 (n : ℕ) : ∃ c, ∀ (W : w508236 n) X, v468098 W X → w591806 W ((X + 2) ^ c) := by
  obtain ⟨c, H⟩ := w230523.Z.w617143 (Fin n)
  refine ⟨c, fun W X ⟨S, b, e⟩ x hx => ?_⟩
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
def v580090 (x : w295602 n ℚ) : w508236 n := LinearMap.ker (dotProductBilin ℚ ℚ x)
theorem v036057 (n : ℕ) : ∃ c, ∀ (V : w508236 n) X, w591806 V X → v468098 V ((X + 2) ^ c) := by
  obtain ⟨c, H⟩ := v569334 n
  refine ⟨c, fun V X h => ?_⟩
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

variable {D : w063846}
theorem w773200 (a : w295602 D.n ℤ) : ad D.L ℚ (w684624 a) = w277309 (ad D.L ℤ a) := by
  ext p q
  simp only [ad, w684624, w277309, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem w215466 {U V : w508236 D.n} {z : w295602 D.n ℚ} : z ∈ w568142 D U V ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z ∈ V := by
  simp only [w568142, Submodule.mem_iInf]; rfl
theorem w201690 (D : w063846) : ∃ C : ℕ, ∀ (a : w295602 D.n ℤ) (X : ℕ), (∀ i, |a i| ≤ X) → ∀ i j, |ad D.L ℤ a i j| ≤ (D.n * (X * C) : ℕ) := by
  obtain ⟨C, h⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n × Fin D.n => (D.L.c p.1 p.2.1 p.2.2).natAbs
  refine ⟨C, fun a X b i j => ?_⟩
  rw [ad, Matrix.sum_apply]
  exact w236842 b fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h (l, i, j)))

theorem den (D : w063846) : ∃ C c : ℕ, ∀ U X y, w591806 U X → D.w496948 U y →
    ∃ N ≤ (D.n * (X * C) + 2) ^ c * (w825663 D.L ℤ).det.natAbs ^ 2, D.v699124 U N := by
  obtain ⟨C, hC⟩ := w201690 D
  obtain ⟨c, H⟩ := w230523.Z.w617143 (Fin D.n)
  refine ⟨C, c, fun U X y h o => ?_⟩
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

open Polynomial in
theorem w942729 : w481345 := fun D => by
  obtain ⟨a, ha⟩ := v569334 D.n
  obtain ⟨b, hb⟩ := v036057 D.n
  obtain ⟨e, he⟩ := w201690 D
  obtain ⟨f, g, hd⟩ := den D
  obtain ⟨c, H⟩ := v024928 ((C D.n * (Polynomial.X * C f) + 2) ^ g * C ((w825663 D.L ℤ).det.natAbs ^ 2) + ((Polynomial.X + 2) ^ b + 2) ^ a +
    (C D.n * ((Polynomial.X + 2) ^ b * (C D.n * (Polynomial.X * C e))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H
  refine ⟨c, fun U X h => ⟨fun y o => (hd U X y h o).imp fun N k => ⟨by have := H X; omega, k.2⟩, fun V h' => ?_⟩⟩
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

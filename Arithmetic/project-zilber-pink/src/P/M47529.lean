import P.M73261
import P.M85756
import P.M74516
import P.M99616

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w466249
open w581521 Matrix w581521.L Function w105255
open W (v699051)
open w926680 (w277309 w380327 w816164 w738794)
open w964983.P (w350410 w744003)
section
variable {S j n : ℕ} (b : w524132 S) {K : Type} [Field K] {x y : K} {H D : w063846}
include b
theorem v512875 : w060607.w857491^[4] (A j S) ≤ A (j + 1) S := (w060607.w461592 (w693945.w641148 b)).trans_eq w693945.w160126.symm
theorem w939312 (h : w123946 (A j S) x) (k : w123946 (A j S) y) : w123946 (A (j + 1) S) (x * y) := w203318 (w060607.w722621 h k (w693945.w220534 b (by norm_num))) (v512875 b)
theorem w189157 (h : w123946 (A j S) x) (k : w123946 (A j S) y) : w123946 (A (j + 1) S) (x + y) := w203318 (w060607.w467931 h k (w693945.w220534 b (by norm_num))) (v512875 b)
theorem w392811 (h : w123946 (A j S) x) (k : w123946 (A j S) y) : w123946 (A (j + 2) S) (x - y) := by
  have o : 1 ≤ A j S := w693945.w220534 b (by norm_num)
  have := w189157 b (w203318 h (w599283 j.le_succ S)) (w939312 b (w060607.w511838 (c := -1) (by rw [abs_neg, abs_one]; exact_mod_cast o) o) k)
  rwa [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
theorem w003850 (l : n ≤ S) {f : Fin n → K} (h : ∀ i, w123946 (A j S) (f i)) : w123946 (A (j + 1) S) (∑ i, f i) :=
  w203318 (w060607.w430289 ((Finset.card_fin n).trans_le (w693945.v381367 l)) fun i _ => h i) (v512875 b)
theorem w027747 {σ τ : Type} {P : Matrix σ (Fin n) ℚ} {Q : Matrix (Fin n) τ ℚ} (l : n ≤ S) (h : w599178 (A j S) P) (k : w599178 (A j S) Q) :
    w599178 (A (j + 2) S) (P * Q) := fun i t => w003850 b l fun a => w939312 b (h i a) (k a t)
theorem w547979 {n' : ℕ} {P : Matrix (Fin n') (Fin n) ℚ} {v : w295602 n ℝ} (l : n ≤ S) (h : w599178 S P) (s : ∀ i, w123946 (A j S) (v i)) (i) :
    w123946 (A (j + 2) S) ((w343542 P *ᵥ v) i) := w003850 b l fun a => w939312 b (w203318 (K.w891315.w174985 (Rat.castHom ℝ) (h i a)) (w214441 j S)) (s a)
theorem w689993 (s : v721114 D.L S) : w599178 (A 3 S) (w825663 D.L ℚ) := fun i k => by
  have o : 1 ≤ S := le_trans (by norm_num) b
  show w123946 _ (((D.L.c i * D.L.c k).trace : ℤ) : ℚ)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  exact w003850 b s.1 fun a => w003850 b s.1 fun t => w939312 (j := 0) b (w060607.w511838 (s.2 ..) o) (w060607.w511838 (s.2 ..) o)
theorem w477336 {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {q : ℚ} (w352859 : v721114 H.L S) (w563522 : v721114 D.L S) (s : v699051 H) (h : w599178 (A 3 S) φ)
    (k : φᵀ * w825663 D.L ℚ * φ = q • w825663 H.L ℚ) (q0 : 0 ≤ q) {Z : ℕ} (l : A 8 S ≤ Z) :
    ∃ a : ℕ, (Z.factorial : ℝ) * q = a ∧ a ≤ Z.factorial * Z := by
  obtain ⟨i, t, n⟩ : ∃ i t, w825663 H.L ℚ i t ≠ 0 := by
    by_contra! z
    have : NeZero H.n := ⟨(w569026.w708367.w951349 s).ne'⟩
    exact w084195 (R := ℚ) H.mem (by rw [show w825663 H.L ℚ = 0 from Matrix.ext z, det_zero])
  have a := w027747 b w563522.1 (w027747 b w563522.1 (P := φᵀ) (fun i j => h j i) (w689993 b w563522)) (w412931 h (w599283 (by omega) S)) i t
  rw [k, Matrix.smul_apply, smul_eq_mul] at a
  have := w939312 b a (K.w891315.w128281 (w203318 (w689993 b w352859 i t) (w599283 (by omega) S)))
  rw [mul_inv_cancel_right₀ n] at this
  obtain ⟨d, u⟩ := (K.v783589.w085240 _ _ (K.w891315.w174985 (Rat.castHom ℂ) this)).2.2.2.2.2.2 q rfl
  obtain ⟨c, hc⟩ := Nat.dvd_factorial q.den_pos (d.trans l)
  refine ⟨c * q.num.natAbs, ?_, Nat.mul_le_mul (Nat.le_of_dvd Z.factorial_pos (Dvd.intro_left _ hc.symm))
    ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le u)).trans l)⟩
  rw [hc, Nat.cast_mul, Nat.cast_mul, Nat.cast_natAbs, abs_of_nonneg (Rat.num_nonneg.2 q0), mul_comm (q.den : ℝ), mul_assoc]
  exact congrArg _ (by exact_mod_cast q.den_mul_eq_num)
end
variable {F : ℕ → ℕ} {D : w063846} {R : ℕ}
theorem v989340 (h : w924324 F) (s : w224615 D R) : ∃ m E π ι, v821721 (m := m) D E π ι ∧ ∀ j, v721114 (E j).L (F R) ∧ w599178 (F R) (π j) ∧ w599178 (F R) (ι j) := by
  obtain ⟨m, E, π, ι, a, p⟩ := h D R s
  have x := fun j => v080706 (a j).2.2.2.2.1 w350410
  refine ⟨m, fun j => w744003 (x j), π, ι, ⟨fun j => ⟨fun e => (a j).2.1.1 ?_, (a j).2.1.2⟩, fun j => ⟨(a j).2.2.2.2.1.1, fun y t =>
    (w964983.P.w088943 (x j)).ge ((a j).2.2.2.2.1.2 y t)⟩, fun j => (a j).2.2.2.2.2.1, fun i j => (a j).2.2.2.2.2.2 i, fun y t =>
      (Finset.sum_congr rfl fun j _ => (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y) (w932100 (ι j) (π j)).symm)).trans (p y t),
        fun _ => rfl⟩, fun j => ⟨(a j).1.2.1, (a j).2.2.1, (a j).2.2.2.1⟩⟩
  obtain ⟨g, g', -, -, u, f⟩ := Z.w384949.w568519 (x j)
  rw [← one_mulVec (E j).y₀, ← mul_eq_one_comm.1 u, ← mulVec_mulVec, f.trans e, mulVec_zero]
theorem v187697 {M w r Z : ℕ} {η : w295602 D.n ℝ → Fin r → ℂ} (h : w240050.w053045 M w η) (l : w ≤ Z) {ι : Type} [Finite ι] (v : ι → w295602 D.n ℝ)
    (m : ∀ i, v i ∈ D.X) : ∃ g ∈ w164613 D (D.w499190 M) Z.factorial, ∀ i, g (v i) ≠ 0 := by
  obtain ⟨⟨𝒯, a, -⟩, w579066, f, -⟩ := h
  obtain ⟨t, ht⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun i => η (v i)) fun i => a.model.ne _ (m i)
  obtain ⟨e, he⟩ := Nat.dvd_factorial w579066 l
  have s : (∑ i, (t fun j => if i = j then 1 else 0) • fun y => η y i) ∈ w164613 D (D.w499190 M) w :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (f i)
  refine ⟨_ ^ e, ⟨pow_mem (S := w964983.P.w902096 D) s.1 e, fun γ c y u => by
    rw [Pi.pow_apply, Pi.pow_apply, s.2 γ c y u, mul_pow, ← pow_mul, he]⟩, fun i => pow_ne_zero e fun z => ht i (Eq.trans ?_ z)⟩
  rw [LinearMap.pi_apply_eq_sum_univ, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem w297599 (cn : w964983.w731612) (w595371 : w738794) (w857745 : w569026.w260610) (g : w265480 F) : w097590 F := fun de w384715 hs D D' α z M R s s' lv sq az p => by
  obtain ⟨m, E, π, ι, c, e⟩ := v989340 de s
  have h : w310518 D D' (w343542 α) z := ⟨w749787.v451631 p.lie, p.w481399.1, p.mem⟩
  have r := w963061 g R
  have b : w524132 (F R) := le_trans s.1 r
  have r1 := w214441 9 (F R)
  have r2 : F (A 9 (F R)) ≤ F (F (F R)) := g.mono (g.le _)
  have w080042 := (w963061 g _).trans r2
  have w354734 := s.2.1.1.trans r
  have w253539 : ∀ i, w123946 (A 0 (F R)) (D.y₀ i) := fun i => w203318 (s.2.2 (i, ())) r
  have w223984 := fun j => w547979 b w354734 (e j).2.1 w253539
  have w392112 : ∀ j, w224615 (E j) (A 9 (F R)) := fun j => ⟨w693945.w641148 b, ⟨(e j).1.1.trans r1, fun i k t => ((e j).1.2 i k t).trans (Nat.cast_le.2 r1)⟩,
    fun i => by rw [c.b j]; exact w203318 (w223984 j i.1) (w599283 (by omega) _)⟩
  have w848444 := fun j => w027747 (j := 0) b w354734 (w412931 sq r) (e j).2.2
  choose q w433707 using fun j => w749787.w529163 (E j) D' _ (c.s j) (v056009 c p.lie j)
  choose a w085426 al using fun j => w477336 b (e j).1 (w892406 s' r).2.1 (c.s j) (w412931 (w848444 j) (w599283 (by omega) _)) (w433707 j) (w374192 c h p.lie (w433707 j))
    ((w599283 (by omega) _).trans w080042)
  choose Γ l1 w079641 using fun j => w384715 (E j) D' _ (w514042 π ι α z j D.y₀) M _ (w392112 j) (w892406 s' (r.trans r1)) (c.s j) (w962210 lv (r.trans r1))
    (w412931 (w848444 j) (w599283 (by omega) _)) (fun i => w189157 b (w547979 b w354734 (w412931 sq r) (fun t => w392811 b (w203318 (w253539 t) (w599283 (by omega) _))
      (w547979 b (e j).1.1 (e j).2.2 (w223984 j) t)) i.1) (w203318 (az i) (r.trans (w214441 8 _)))) (v056009 c p.lie j) (w908345 c h j _) (w377402 c h w350410 _ w350410)
  have n' := s'.2.1.1.trans (r.trans (r1.trans w080042))
  have w971215 := w354734.trans (r1.trans w080042)
  have w807418 := fun j => v498322 (S := w534253 (π j)) (fun β i => c.w807418 (fun j => w011351 (w412931 (e j).2.1 (r1.trans w080042)))
    (fun j => w011351 (w412931 (e j).2.2 (r1.trans w080042))) dvd_rfl i j) (l1 j).2.1.ne'
  have w357546 : ∀ j, ∃ w r η, w ≤ F (F (F R)) ∧ w240050.w053045 (D := E j) 3 w (r := r) η := fun j =>
    let ⟨w, r, η, _, u, v, _⟩ := hs _ _ (w392112 j) _ le_rfl 3 1 ⟨three_pos, dvd_rfl, w693945.w220534 b (by norm_num)⟩ one_pos (w693945.w220534 b (by norm_num))
    ⟨w, r, η, (le_self_add.trans u).trans r2, v.1⟩
  have o : ∀ {x}, x ≤ A 5 (F (F (F R))) → x ≤ w733626 F R := fun t => w974910 g t
  replace b : w524132 (F (F (F R))) := le_trans b (r1.trans w080042)
  generalize F (F (F R)) = Z at r2 w085426 al n' w971215 w807418 w357546 o b
  have f1 := w693945.w249014 b (j := 0) (le_refl Z)
  have u : ∀ {x i j}, x ≤ A i Z → i ≤ j → x ≤ A j Z := fun t l => t.trans (w599283 l Z)
  refine ⟨(⨅ j, v024928 (w534253 (π j)) (D.w499190 (3 * (Z.factorial * Z.factorial))) (Γ j)) ⊓ D.w499190 (3 * (Z.factorial * Z.factorial)),
    Z.factorial * Z.factorial * Z.factorial, Z.factorial * Z * Z.factorial * Z.factorial, w157467 (w805267 (Y := Z ^ m) inf_le_right ?_
      (by positivity) (dvd_mul_right _ _)) (o (w693945.v665522 b (u (w693945.w857491 b (j := 0) (le_refl Z) (c.w206267.trans w971215)) (by omega))
        (w693945.w857491 b (w693945.v665522 b (w693945.w220534 b (by norm_num)) (w693945.v665522 b f1 f1)) (u (w693945.w857491 b (j := 0) w971215 (w693945.w220534 b (by norm_num))) (by omega))))),
    by positivity, o (w693945.ad b (u (w693945.v665522 b (w693945.v665522 b f1 f1) (u f1 (by omega))) (by omega))
      (w693945.v665522 b (w693945.v665522 b (w693945.v665522 b f1 (w214441 1 Z)) (u f1 (by omega))) (u f1 (by omega)))), fun Ξ t => v537254 c h p.lie cn w595371 w857745 lv.2.1 w433707 w085426 n'
        (fun j => Nat.mul_le_mul_right _ (al j)) (fun β i => ?_) t fun j => ?_⟩
  · rw [Subgroup.inf_relIndex_right]
    exact ⟨Subgroup.relIndex_iInf_ne_zero fun j => (w807418 j).1, (Subgroup.relIndex_iInf_le _).trans ((Finset.prod_le_pow_card _ _ _
      fun j _ => (w807418 j).2.trans ((l1 j).2.2.trans r2)).trans_eq (by rw [Finset.card_fin]))⟩
  · refine ⟨la (Subgroup.mem_inf.1 i).2, fun j => ?_⟩
    obtain ⟨-, δ, d, k⟩ := w081282.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 i).1 j)
    exact ⟨δ, (l1 j).1 d, k, w079641 j δ d⟩
  · obtain ⟨w, r, η, v, k⟩ := w357546 j
    obtain ⟨f, x, y⟩ := v187697 k v (fun i : Ξ => w343542 (π j) *ᵥ i.1) fun i => v080706 (c.h j) (t i.2)
    exact ⟨f, x, fun i m => y ⟨i, m⟩⟩
end w399838.w561525.w466249

import P.M61270

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.R
open Matrix Module w581521.L w581521.w234091 w581521.E w581521.LT w810138.w250134
open w926680 (w871141)
variable {D D' : w063846} {U : w508236 D.n} {y : w295602 D.n ℝ}

theorem w373349 (w485162 : F.w814132) {α : w271790 D D'} (h : D.Hom D' α) (t : D.v970510 U y) : w496833 D'.L (v015092 (v657442 D' (U.map α.mulVecLin))) ∧
    (∀ a b, w871141 α *ᵥ w059037 D.L a b = w059037 D'.L (w871141 α *ᵥ a) (w871141 α *ᵥ b)) ∧ (∀ a ∈ v015092 U, w871141 α *ᵥ a ∈ v015092 (v657442 D' (U.map α.mulVecLin))) ∧
    ∀ e, w609625 D'.L (v015092 (v657442 D' (U.map α.mulVecLin))) e → ∀ b, ∃ a ∈ v015092 U, (e * w871141 α) *ᵥ a = e *ᵥ b := by
  have s := w569572 w485162 ((w182181 h t.1.1).w983705 t)
  refine ⟨s, fun a b => ?_, w210872 fun a u => w342161 α a ▸ w451526 (w510716 ⟨a, u, rfl⟩), fun e f b => (f.w069986 s b).elim fun c u =>
    u.2 ▸ w210872 (V := (v015092 U).map (e * w871141 α).mulVecLin) (w660168 fun a v => ⟨_, w451526 v, by
      rw [mulVecLin_apply, mulVecLin_apply, ← w342161, mulVec_mulVec]⟩) c u.1⟩
  rw [w059037, w059037, w605519, w605519 (w871141 α *ᵥ a), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
  refine congrArg _ (w770441 (U := ⊤) (fun c _ => ?_) a (Top.U.w205845 a))
  rw [← mulVec_mulVec, ← mulVec_mulVec, w605519 b, w605519 (w871141 α *ᵥ b), mulVec_neg, w342161, w953561, w953561, mulVec_mulVec, mulVec_mulVec]
  exact congrArg (fun A => -(A *ᵥ b)) ((w709852 _ _).symm.trans ((congrArg w871141 (h.1 c)).trans (w709852 _ _)))
theorem w894230 (w485162 : F.w814132) {ι : Type} [Fintype ι] {E : ι → w063846} {α : ∀ j, w271790 D (E j)} {β : ∀ j, w271790 (E j) D} {B : ℕ} (t : D.v970510 U y)
    (h : ∀ j, D.Hom (E j) (α j) ∧ w381785 B (w871141 (β j)) ∧ w381785 B (w871141 (w825663 (E j).L ℚ)⁻¹)) {n : ℕ} (hn : ∀ j, (E j).n ≤ n) (b : 0 < B)
    (l : ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a) (H : ∀ j j' e e' (ψ : w892880 (E j').n (E j).n ℂ),
      (¬ ∀ a ∈ U, α j *ᵥ a = 0) → (¬ ∀ a ∈ U, α j' *ᵥ a = 0) →
      w609625 (E j).L (v015092 (v657442 _ (U.map (α j).mulVecLin))) e → w609625 (E j').L (v015092 (v657442 _ (U.map (α j').mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ v015092 U, ψ *ᵥ w871141 (α j) *ᵥ a = (e' * w871141 (α j')) *ᵥ a) → w381785 B ψ) {P} (p : w609625 D.L (v015092 U) P) :
    w381785 ((B * B ^ n) ^ Fintype.card ι * B * ((B * B ^ n) ^ Fintype.card ι * 1) * (D.n * (2 * D.n) ^ 2)) P := by
  have s := w082310 t.1 ((w485162 D U y).2 t).2.1.ge
  have i := fun j => w373349 w485162 (h j).1 t
  choose T t0 t1 t2 using fun j => (i j).1.v989340
  have v := fun j e f d => v308409 s (i j).1 p f (i j).2.1 (i j).2.2.1 ((i j).2.2.2 e f) d (w035405 D) (mul_eq_one_comm.1 (w035405 _))
  have n0 : ∀ j (e : w427199 (E j).n ℂ), e * w871141 (α j) * P ≠ 0 → ¬ ∀ a ∈ U, α j *ᵥ a = 0 := fun j e d z => d (ext_iff_mulVec.2 fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, w770441 (B := 0) (fun c u => by rw [w342161, z c u, map_zero, zero_mulVec]) _ (p.le a),
      zero_mulVec, mulVec_zero, zero_mulVec])
  have e1 : ∑ j, w871141 (β j) * ∑ e ∈ T j, e * w871141 (α j) * P = P := ext_iff_mulVec.2 fun a => by
    have := w770441 (A := ∑ j, w871141 (β j) * w871141 (α j)) (B := 1) (fun c u => by
      simp only [sum_mulVec, ← mulVec_mulVec, w342161, ← map_sum, l c u, one_mulVec]) _ (p.le a)
    simpa only [sum_mulVec, ← mulVec_mulVec, one_mulVec, fun j => t2 j _ ((i j).2.2.1 _ (p.le a))] using this
  obtain ⟨j, -, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e1.trans_ne p.ne)
  obtain ⟨e, u, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun z => d ((congrArg _ z).trans (Matrix.mul_zero _))
  obtain ⟨v1, g, g1, g2, w731638, m, m', m1, w066881, w894543⟩ := v j e ((t1 j e).1 u) d
  have w969539 : w381785 ((B * B ^ n) ^ Fintype.card ι) g := by
    rw [← g2, ← e1, Matrix.sum_mul]
    refine w955051 (fun j' _ => ?_) (by positivity) le_rfl
    rw [Matrix.mul_assoc, Matrix.sum_mul]
    refine (h j').2.1.mul (w955051 (fun e' u' => ?_) b ((t0 j').trans (hn j')))
    by_cases d' : e' * w871141 (α j') * P = 0
    · rw [d', Matrix.zero_mul]
      exact w770747.le b
    refine H j j' e e' _ (n0 j e d) (n0 j' e' d') ((t1 j e).1 u) ((t1 j' e').1 u') (by rw [Matrix.mul_assoc, g1]) fun a w => ?_
    rw [Matrix.mul_assoc _ P, g2, ← mulVec_mulVec _ _ g, ← g1, ← mulVec_mulVec _ g, mulVec_mulVec a e, v1 a w,
      mulVec_mulVec a _ P, mulVec_mulVec a g, w731638, ← (v j' e' ((t1 j' e').1 u') d').1 a w]
  exact (((w969539.mul (h j).2.2).mul (w969539.v159054.mul (w847440 (w825663 D.L ℤ)))).v964276 m1 w894543).le (Nat.mul_le_mul_left _ w066881)

theorem w583579 (w293067 : w883958) (w222901 : w112019) (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (w599009 : F.w997614) (fd : F.w298796) (w207706 : w931733)
    (m0 : v132643) (k : K) (w130284 : w825489) (w159225 : w628073) (pc : w516496) (sp : w792789) (w942729 : w481345) (p0 : w453409) (t1 : v999912) (w748634 : w276988) (on : w174642.w242089) (S : w911996) :
    w058167 S := fun X ty w456816 r1 pa D => by
  obtain ⟨ι, _, E, α, β, a1, a2⟩ := v602423 X w924829 w497427 w485162 sp on D
  choose 𝒰 c₁ u1 w780697 w991243 using fun j => (a1 j).2.2.elim fun U₀ u => w086941 X ty w456816 r1 w293067 w222901 lv w924829 w485162 w599009 fd w942729 p0 t1 w748634 (a1 j).1 u.1
    (a1 j).2.1 u.2
  choose c₂ u4 using fun p : ι × ι => v224196 (D := D) pa w207706 w924829 m0 k w130284 w159225 pc (a1 p.1).2.1 (u1 p.1) (u1 p.2) (w780697 p.1) (w780697 p.2)
  choose c₃ w801816 using fun j => w363290 (β j)
  choose c₄ w287050 using fun j => w363290 (w825663 (E j).L ℚ)⁻¹
  obtain ⟨n, hn⟩ := Finite.exists_le fun p : ι × ι => c₁ p.1 + c₂ p + c₃ p.1 + c₄ p.1 + (E p.1).n
  replace hn : ∀ j j', c₁ j + c₂ (j, j') + c₃ j + c₄ j + (E j).n ≤ n := fun j j' => hn (j, j')
  obtain ⟨e, w747348⟩ : w497977 fun Z => (Z ^ (n + 1)) ^ n + n := by pb
  obtain ⟨c, w583709⟩ : w497977 fun Z => ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * Z ^ e * ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * 1) *
    (D.n * (2 * D.n) ^ 2) + 1) ^ D.n := by pb
  refine ⟨2 * (c * D.n), fun y k η U i h ex => ?_⟩
  have w838305 : (2 : ℝ) ≤ finrank ℚ k + η + 2 := le_add_of_nonneg_left (by have := h.1; positivity)
  obtain ⟨Z, w617143, w020316, w209388⟩ : ∃ Z : ℕ, finrank ℚ k + η + 2 ≤ Z ∧ 2 ≤ Z ∧ Z ≤ (finrank ℚ k + η + 2) ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans w838305)
    exact ⟨_, Nat.le_ceil _, Nat.cast_le.1 (w838305.trans (Nat.le_ceil _) :), by nlinarith⟩
  have z0 : 0 < Z := by omega
  have w544947 : ∀ U, w767836 D U y → w988684 D y U → ∃ N ≤ Z ^ c, D.v699124 U N := fun U ex m => by
    choose γ g1 g2 using fun j => w991243 j y k η U Z (Z ^ (n + 1)) i h ex w617143 (Nat.pow_le_pow_right z0 (by have := hn j j; omega))
    have w731638 : ∀ j, (¬ ∀ a ∈ U, (w430843 (γ j) * α j) *ᵥ a = 0) → v528738 S U y (𝒰 j) (w430843 (γ j) * α j) (Z ^ (n + 1)) := fun j d =>
      g2 j ((w768470 w924829 w497427 w485162 sp (a1 j).1 m).resolve_right fun z => d fun a u => by rw [← mulVec_mulVec, z a u, mulVec_zero])
    have w969539 : n ≤ Z ^ e := le_add_self.trans (w747348 Z w020316)
    refine (w694301 ex.1.1 (w082310 ex.1.1 ((w485162 D U y).2 ex.1).2.1.ge) (Nat.succ_pos _) fun P p => (w894230 w485162 (n := n) (B := Z ^ e)
      (α := fun j => w430843 (γ j) * α j) (β := fun j => β j * w430843 (γ j)⁻¹) ex.1 (fun j => ⟨w110854 (a1 j).1 ((lv _ 3).2 _
        (((lv _ 3).1 _).1 (g1 j)).1).2.2, ?_, (w287050 j).le (by have := hn j j; omega)⟩) (fun j => le_add_self.trans (hn j j))
      (by positivity) (fun a u => by simpa only [← mulVec_mulVec, w002485] using a2 U y ex m a u) (fun j j' e e' ψ d d' f f' p1 p2 =>
        (u4 (j, j') U y _ _ _ e e' ψ (w020316.trans (Nat.le_self_pow n.succ_ne_zero Z)) ex.1.1 (w731638 j d) (w731638 j' d') f f' p1 p2).le
          ((Nat.pow_le_pow_right (by positivity) (by have := hn j j'; omega)).trans (le_self_add.trans (w747348 Z w020316)))) p).le
        (Nat.le_succ _)).imp fun N u => ⟨u.1.trans (w583709 Z w020316), u.2⟩
    rw [w709852, show w871141 (w430843 (γ j)⁻¹) = (γ j)⁻¹.1.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _]
    exact ((w801816 j).mul (w847440 _)).le (by have := hn j j; omega)
  obtain ⟨N, n1, w570428⟩ : ∃ N ≤ (Z ^ c) ^ finrank ℚ U, D.v699124 U N := by
    induction U using WellFoundedLT.induction with | _ U ih =>
    by_cases d : U = ⊥
    · exact ⟨1, Nat.one_le_pow _ _ (by positivity), one_pos, fun a => ⟨0, w342578 ▸ zero_mem U, fun x u => by
        rw [show x = 0 from d.le u, mulVec_zero, dotProduct_zero]⟩⟩
    obtain ⟨V, V', v1, v2, v3, rfl, w269817⟩ := split w924829 w497427 w485162 ex.1 ex.2.1 d
    obtain ⟨N, n1, w570428⟩ := w544947 V (w099896 ex v1.1.1 le_sup_left) v1
    obtain ⟨N', w074350, w809400⟩ := ih V' w269817 (w099896 ex v2 w269817.le)
    exact ⟨N' * N, (Nat.mul_le_mul w074350 n1).trans (Nat.pow_le_pow_right (i := _ + 1) (by positivity) (Submodule.finrank_lt_finrank_of_lt w269817)),
      w791464 (v481606 w570428 w809400.1) (mul_comm N N' ▸ v481606 w809400 w570428.1) ((w485162 D V y).2 v1.1.1).2.1 v3⟩
  refine ⟨N, w570428, le_trans ?_ ((pow_le_pow_left₀ Z.cast_nonneg w209388 _).trans_eq (pow_mul _ _ _).symm)⟩
  exact_mod_cast n1.trans ((Nat.pow_le_pow_right (by positivity) (U.finrank_le.trans_eq (finrank_fin_fun ℚ))).trans_eq
    (pow_mul _ _ _).symm)

end w581521.w209888.R

import P.M71375
import P.M72960
import P.M78420

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.Z.v080436
open Matrix Complex MvPolynomial w581521.w063846 w581521.H w581521.L w581521.w234091
open w810138 (w478944)
open w810138.F (v343061 w340002)
open w581521.v783488 (w122178)
open w581521.w964983 (w731612)
open w581521.w964983.P (w902096)
variable {M k l : ℕ} {D : w063846} {α : w427199 D.n ℚ} {γ : w473129 D.n} {x y : w295602 D.n ℝ} {f f' : w295602 D.n ℝ → ℂ} {ι ι' : Type}

def w065886 (E : Set (ι → ℂ)) (z : ι → ℂ) : Prop := ∀ P : MvPolynomial ι ℂ, (∀ e ∈ E, eval e P = 0) → eval z P = 0
theorem w065886.map {E : Set (ι → ℂ)} {E' : Set (ι' → ℂ)} {z : ι → ℂ} (h : w065886 E z) (g : ι' → ι) (m : ∀ e ∈ E, e ∘ g ∈ E') :
    w065886 E' (z ∘ g) := fun P a => (eval_rename _ _ _).symm.trans (h _ fun e b => (eval_rename _ _ _).trans (a _ (m e b)))
theorem w065886.eq {E : Set (ι → ℂ)} {z : ι → ℂ} (h : w065886 E z) (P Q : MvPolynomial ι ℂ) (a : ∀ e ∈ E, eval e P = eval e Q) :
    eval z P = eval z Q := sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h _ fun e b => (map_sub _ _ _).trans (sub_eq_zero.2 (a e b))))
theorem w615984 [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) (c : ℂ) (u : ι → ℂ) :
    eval (c • u) P = c ^ k * eval u P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d a => ?_
  rw [← h (mem_support_iff.1 a), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, mul_left_comm,
    ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by simp [mul_pow])
theorem w489201 (θ : w295602 D.n ℝ → ι → ℂ) (c₀ : ι) (x : w295602 D.n ℝ) : v343061 θ c₀ x = (θ x c₀)⁻¹ • θ x :=
  _root_.funext fun _ => div_eq_inv_mul _ _
theorem w530983 [Fintype ι] {θ : w295602 D.n ℝ → ι → ℂ} {𝒯} (h : D.Base M θ 𝒯) {c₀ : ι} {u : ι → ℂ}
    (z : w065886 {e | ∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ e = v343061 θ c₀ x} u) (t : ∃ T ∈ 𝒯, ∏ i ∈ T, u i ≠ 0) :
    ∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ u = v343061 θ c₀ x := by
  have o : u c₀ = 1 := by
    simpa only [eval_X, map_one] using z.eq (MvPolynomial.X c₀) 1 (by
      rintro _ ⟨x, -, a, rfl⟩
      rw [eval_X, map_one]; exact div_self a)
  obtain ⟨x, m, p⟩ := h.model.image u (Function.ne_iff.2 ⟨c₀, o.trans_ne one_ne_zero⟩) t fun k P a b => z P (by
    rintro _ ⟨x, m, -, rfl⟩
    rw [w489201, w615984 a, b x m, mul_zero])
  exact ⟨x, m, (w854379 p c₀).1 (o.trans_ne one_ne_zero), _root_.funext fun b =>
    ((congrArg (u b / ·) o).trans (div_one _)).symm.trans (w772619 p c₀ b)⟩

theorem w186267 (h : D.w387038 M k f) (h' : D.w387038 M l f') : D.w387038 M (k + l) fun y => f y * f' y :=
  ⟨(w902096 D).mul_mem h.1 h'.1, fun γ g y m => by beta_reduce; rw [h.2 γ g y m, h'.2 γ g y m]; ring⟩
theorem w638585 (h : D.w387038 M k f) (l : ℕ) : D.w387038 M (k * l) fun y => f y ^ l :=
  ⟨(w902096 D).pow_mem h.1 l, fun γ g y m => by beta_reduce; rw [h.2 γ g y m]; ring⟩
variable (cn : w731612) (c : w122178 D) (I : D.v463352 D α) (L : ∀ γ ∈ D.w499190 M, ∃ δ ∈ D.w499190 3, α * w430843 γ = w430843 δ * α)
include cn c I L
theorem w359074 (h : D.w387038 3 k f) : D.w387038 M k (w240050.v276258 D (w343542 α) k f) := by
  refine ⟨w240050.K.w719392 cn w764984 w926741 c (w240050.K.w011259 I) h.1, fun γ g y m => ?_⟩
  obtain ⟨δ, d, e⟩ := L γ g
  have z : ∀ γ : w473129 D.n, (w656176 ℝ γ).map ofReal = γ.1.map (Int.cast : ℤ → ℂ) := fun γ => Matrix.ext fun _ _ => ofReal_intCast _
  have e0 := congrArg (fun A => (w343542 A).map ofRealHom) e
  simp only [w932100, w555126, Matrix.map_mul] at e0
  have e1 := ((w240050.K.w692588 cn (w240050.K.w818455 cn g) m).2 _).symm.trans ((congrArg (D.w825404 · y) e0).trans
    ((w240050.K.w692588 cn (w240050.K.w011259 I) m).2 _))
  have e2 : D.w825404 ((w343542 α).map ofReal) (v089970 γ y) * D.w825404 (γ.1.map Int.cast) y =
      D.w825404 (δ.1.map Int.cast) (v481252 D α y) * D.w825404 ((w343542 α).map ofReal) y := by rw [← z, ← z]; exact e1
  have w694113 : v481252 D α (v089970 γ y) = v089970 δ (v481252 D α y) := by rw [← w442933, ← w442933, ← w873907, e, w873907]
  change f (v481252 D α (v089970 γ y)) / _ = _ * (f (v481252 D α y) / _)
  rw [w694113, h.2 δ d _ (w430380 I m), mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (w240050.K.w692588 cn (w240050.K.w011259 I) (w308752 g m)).1)
    (pow_ne_zero _ (w240050.K.w692588 cn (w240050.K.w011259 I) m).1), mul_right_comm, ← mul_pow, ← e2, mul_pow]
  ring
theorem w638825 (C : D.v410370) (M0 : 0 < M) (w654583 : 3 ∣ M) {c₀ : Fin (C.r M)} {a : Fin (C.r 3)} {z : Fin (C.r M) ⊕ Fin (C.r 3) → ℂ}
    (h : w065886 {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ e ∘ .inl = v343061 (C.θ M) c₀ x ∧ e ∘ .inr = v343061 (C.θ 3) a (v481252 D α x)} z)
    (m : x ∈ D.X) (n : C.θ M x c₀ ≠ 0) (e : z ∘ .inl = v343061 (C.θ M) c₀ x) : z ∘ .inr = v343061 (C.θ 3) a (v481252 D α x) := by
  obtain ⟨k, -, h3⟩ := (w462446 C).full
  obtain ⟨K, K0, hM⟩ := (C.base M M0 w654583).1.full
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero K0.ne'
  have f := fun b => w359074 cn c I L ((h3 1 fun y => C.θ 3 y b).2 ⟨_, isHomogeneous_X ℂ b, fun y _ => (eval_X _).symm⟩)
  choose B w747348 w583709 using fun a b => (hM (k * 1) _).1 ((show k * 1 * K + k * 1 = (K + 1) * (k * 1) by ring) ▸
    w186267 (w638585 (f a) K) (f b))
  have w450000 : ∀ x ∈ D.X, C.θ M x c₀ ≠ 0 → ∃ J, J ≠ 0 ∧ ∀ a b,
      eval (v343061 (C.θ M) c₀ x) (B a b) = J * (C.θ 3 (v481252 D α x) a ^ K * C.θ 3 (v481252 D α x) b) := fun x m n =>
    ⟨_, mul_ne_zero (pow_ne_zero (k * 1) (inv_ne_zero n)) (pow_ne_zero (K + 1) (inv_ne_zero (pow_ne_zero (k * 1)
      (w240050.K.w692588 cn (w240050.K.w011259 I) m).1))), fun a b => by
        rw [w489201, w615984 (w747348 a b), ← w583709 a b x m]
        change _ * ((C.θ 3 (v481252 D α x) a / _) ^ K * (C.θ 3 (v481252 D α x) b / _)) = _
        generalize D.w825404 ((w343542 α).map ofReal) x ^ (k * 1) = j
        ring⟩
  have r : ∀ (s t s' t' : Fin (C.r 3)) (P Q : MvPolynomial (Fin (C.r 3)) ℂ), (∀ w : Fin (C.r 3) → ℂ,
      w s ^ K * w t * eval (fun b => w b / w a) P = w s' ^ K * w t' * eval (fun b => w b / w a) Q) →
      C.θ 3 (v481252 D α x) s ^ K * C.θ 3 (v481252 D α x) t * eval (z ∘ .inr) P =
        C.θ 3 (v481252 D α x) s' ^ K * C.θ 3 (v481252 D α x) t' * eval (z ∘ .inr) Q := fun s t s' t' P Q w => by
    have := h.eq (rename .inl (B s t) * rename .inr P) (rename .inl (B s' t') * rename .inr Q) (by
      rintro y ⟨x, m, n, e, e'⟩
      obtain ⟨J, -, w513829⟩ := w450000 x m n
      simp only [map_mul, eval_rename, e, e', w513829, mul_assoc J]
      exact congrArg _ (w _))
    obtain ⟨J, w847787, w513829⟩ := w450000 x m n
    simp only [map_mul, eval_rename, e, w513829, mul_assoc J] at this
    exact mul_left_cancel₀ w847787 this
  funext b
  change z (.inr b) = C.θ 3 (v481252 D α x) b / C.θ 3 (v481252 D α x) a
  obtain ⟨s, s0⟩ := Function.ne_iff.1 ((w462446 C).model.ne _ (w430380 I m))
  have r1 := r a a a b (MvPolynomial.X b) (MvPolynomial.X a) fun w => by simp only [eval_X]; ring
  have r2 := r a a a a (MvPolynomial.X a) 1 fun w => by by_cases o : w a = 0 <;> simp [o]
  have w080042 := r s s a a (MvPolynomial.X b) (MvPolynomial.X s ^ (K + 1) * MvPolynomial.X b) fun w => by
    by_cases o : w a = 0
    · simp [o]
    · simp only [map_mul, map_pow, eval_X, div_pow]
      field_simp
      ring
  simp only [eval_X, map_one, Function.comp_apply] at r1 r2 w080042
  generalize C.θ 3 (v481252 D α x) = w at r1 r2 w080042 s0
  by_cases o : w a = 0
  · rw [o, mul_zero, zero_mul] at w080042
    rw [o, div_zero]
    exact (mul_eq_zero.1 w080042).resolve_left (mul_ne_zero (pow_ne_zero _ s0) s0)
  · rw [mul_left_cancel₀ (mul_ne_zero (pow_ne_zero K o) o) r2, mul_one, mul_assoc] at r1
    exact (eq_div_iff o).2 ((mul_comm _ _).trans (mul_left_cancel₀ (pow_ne_zero K o) r1))
omit cn c I L

variable (C : D.v410370) {σ : ℂ ≃+* ℂ}
theorem w392296 (M0 : 0 < M) (w654583 : 3 ∣ M) : C.ζ M ∈ w340002 := mem_algebraicClosure_iff.2 (C.base M M0 w654583).2
theorem w949594 {θ : w295602 D.n ℝ → ι → ℂ} (h : w810138.F.v089376 D.X θ σ x y) (a : ι) : θ y a ≠ 0 ↔ θ x a ≠ 0 :=
  (w854379 h.2.2 a).trans (map_ne_zero σ)
theorem w217535 {θ : w295602 D.n ℝ → ι → ℂ} (h : w810138.F.v089376 D.X θ σ x y) (a b : ι) : σ (v343061 θ a x b) = v343061 θ a y b :=
  (map_div₀ σ _ _).trans (w772619 h.2.2 a b).symm
theorem w374647 (M0 : 0 < M) (w654583 : 3 ∣ M) (w209388 : σ (C.ζ 3) = C.ζ 3) (w966821 : σ (C.ζ M) = C.ζ M) (m : x ∈ D.X) {c₁}
    (n : C.θ 3 x c₁ ≠ 0) (h : ∀ i, σ (v343061 (C.θ 3) c₁ x i) = v343061 (C.θ 3) c₁ x i) :
    ∃ γ ∈ D.w499190 3, ∃ u, C.w180751 σ x (v089970 γ x) u ∧ w217210 M (u M) 1 := by
  obtain ⟨x', u, a, b⟩ := (C.ex M σ M0 w654583 w966821).1 x m
  have j := (C.ex 3 σ three_pos dvd_rfl w209388).2 _ _ _ a (C.wf _ _ _ _ a).2.2.1
  obtain ⟨γ, g, rfl⟩ := ((w462446 C).sep _ m _ j.2.1).1 (w416847 n ((w949594 j _).2 n) fun i => (w217535 j _ i).symm.trans (h i))
  exact ⟨γ, g, u, a, b⟩

theorem w499190 (cn : w731612) (ch : v783488.w832119) (w109143 : w810138.F.w410957) (w391106 : w431403) (ga : w994896) : w681056 := by
  intro D C M a 𝒜 c₀ L p m n
  obtain ⟨c, -⟩ := ch D
  have w654583 := v395425 L
  refine ⟨fun y hy t => ?_, fun c₁ j n1 => ?_⟩
  · have z : w065886 {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ e = v066965 C M 𝒜 c₀ x} y := fun P h => hy P (w391106 _ _ P fun σ s => by
      have w966821 := s _ (w392296 C L.1 w654583)
      obtain ⟨x, u, a1, a2⟩ := (C.ex M σ L.1 w654583 w966821).1 p m
      have j := (C.ex M σ L.1 w654583 w966821).2 _ _ _ a1 a2
      exact h _ ⟨x, j.2.1, (w949594 j _).2 n, _root_.funext
        (ga D C M a 𝒜 σ p x u L (s _ (w392296 C three_pos dvd_rfl)) w966821 a1 a2 c₀)⟩)
    obtain ⟨x, a1, a2, a3⟩ := w530983 (C.base M L.1 w654583).1 (z.map .inl (by
      rintro _ ⟨x, a1, a2, rfl⟩; exact ⟨x, a1, a2, rfl⟩)) t
    refine ⟨x, a1, a2, _root_.funext ?_⟩
    rintro (j | ⟨i, s, b⟩)
    · exact (congrFun a3 j).symm
    · exact (congrFun (w638825 cn c (L.2.1.choose_spec.2 i).1.1 (L.2.2 i) C L.1 w654583 (a := s)
        (z.map (Sum.map id fun b => (i, s, b)) (by rintro _ ⟨x, a1, a2, rfl⟩; exact ⟨x, a1, a2, rfl, rfl⟩)) a1 a2 a3) b).symm
  · rw [← IntermediateField.isAlgebraic_adjoin_iff]
    have k : ∀ i, v343061 (C.θ 3) c₁ p i ∈ IntermediateField.adjoin ℚ (Set.range (v343061 (C.θ 3) c₁ p)) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    haveI : Countable (IntermediateField.adjoin ℚ (Set.range (v343061 (C.θ 3) c₁ p))) := Cardinal.mk_le_aleph0_iff.1
      ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans (max_le (max_le Cardinal.mk_le_aleph0
        (Set.finite_range _).countable.le_aleph0) le_rfl))
    generalize IntermediateField.adjoin ℚ (Set.range (v343061 (C.θ 3) c₁ p)) = F at *
    haveI : Countable (w427199 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
    haveI : Countable (w473129 D.n) := Units.val_injective.countable
    have z : ∀ M, 0 < M → 3 ∣ M → C.ζ M ∈ algebraicClosure F ℂ := fun M a b =>
      mem_algebraicClosure_iff.2 ((C.base M a b).2.tower_top F)
    have : IsAlgebraic (algebraicClosure F ℂ) (v066965 C M 𝒜 c₀ p j) := (w109143 (algebraicClosure F ℂ).toSubfield
      ((Algebraic.countable F ℂ).mono fun a h => mem_algebraicClosure_iff.1 h).to_subtype).2.1 _
        ((Set.countable_range fun γ : w473129 D.n => v066965 C M 𝒜 c₀ (v089970 γ p) j).mono (by
          rintro _ ⟨σ, s, rfl⟩
          have w209388 := s _ (z 3 three_pos dvd_rfl)
          have w966821 := s _ (z M L.1 w654583)
          obtain ⟨γ, -, u, a1, a2⟩ := w374647 C L.1 w654583 w209388 w966821 m n1 fun i =>
            s _ ((algebraicClosure F ℂ).algebraMap_mem ⟨_, k i⟩)
          exact ⟨γ, (ga D C M a 𝒜 σ p _ u L w209388 w966821 a1 a2 c₀ j).symm⟩))
    exact this.restrictScalars F

end w581521.Z.v080436

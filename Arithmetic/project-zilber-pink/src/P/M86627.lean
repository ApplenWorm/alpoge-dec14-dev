import P.M08344
import P.M40905
import P.M33808
import P.M53158
import P.M70457
set_option autoImplicit false
noncomputable section

namespace w581521.w632733.T
open Matrix w581521.w612598.Q w581521.w632733.K
open W (w039537 w093127 w748115 v699051 v441415 w134706 v413262 v033979 v200799 w241030 w467740 w213904 w921278 w137743 w156585)
open w926680 (w925012 Span w300119)
open w569026.w708367 (w278755 v481606 w871686)
open W.w703024 (w255593)

def w599178 (C : ℕ) (s : ℕ → ℕ) : Prop := ∀ i j, i < j → (6 * s i + 2) ^ (C + 6) ≤ s j
def v562041 (C Y : ℕ) : ℕ → ℕ
  | 0 => Y
  | k + 1 => (6 * v562041 C Y k + 2) ^ (C + 6)
section
variable {C C' Y a c : ℕ} {s s' : ℕ → ℕ}
theorem w599178.p (q : w599178 C s) (i j : ℕ) (ha : a ≤ 6 * s i + 2) (hc : c ≤ C + 6 := by omega) (h : i < j := by omega) : a ^ c ≤ s j :=
  ((Nat.pow_le_pow_left ha c).trans (Nat.pow_le_pow_right (by omega) hc)).trans (q i j h)
theorem w599178.v153197 (q : w599178 C s) (i j : ℕ) (h : i < j := by omega) : 6 * s i + 2 ≤ s j := (pow_one _).symm.trans_le (q.p i j le_rfl)
theorem w599178.m (q : w599178 C s) (i j : ℕ) {b : ℕ} (ha : a ≤ 6 * s i + 2) (hb : b ≤ 6 * s i + 2) (h : i < j := by omega) : a * b ≤ s j :=
  ((Nat.mul_le_mul ha hb).trans_eq (sq _).symm).trans (q.p i j le_rfl)
theorem w599178.w807418 (q : w599178 C s) (h : C' ≤ C := by omega) : w599178 C' s := fun i j _ => q.p i j le_rfl
theorem w599178.v156606 (q : w599178 C s) (a : ℕ) : w599178 C fun k => s (a + k) := fun _ _ h => q _ _ (by omega)
theorem w599178.w392675 (q : w599178 C s) (q' : w599178 C s') (l : ∀ k, s k ≤ s' k) (a b : ℕ) (h : a ≤ b := by omega) :
    w599178 C fun k => if k < 6 then s (a + k) else s' (b + k) := fun i j m => by
  beta_reduce
  split_ifs
  exacts [q _ _ (by omega), (q _ _ (by omega)).trans (l _), by omega, q' _ _ (by omega)]
theorem w130958 : w599178 C (v562041 C Y) := fun _ _ h => monotone_nat_of_le_succ (f := v562041 C Y) (fun k =>
  le_trans (by omega) (Nat.le_self_pow (n := C + 6) (by omega) (6 * v562041 C Y k + 2))) (Nat.succ_le_of_lt h)
theorem w599178.v494659 (q : w599178 C s) (h : Y ≤ s 0) : ∀ k, v562041 C Y k ≤ s k
  | 0 => h
  | k + 1 => q.p k (k + 1) (by have := q.v494659 h k; omega) le_rfl
theorem w960100 (C a k : ℕ) : ∃ c : ℕ, ∀ (X : ℕ) (L : ℝ), 0 ≤ L → (v562041 C (X + a + ⌈L⌉₊) k : ℝ) ≤ (X + L + 2) ^ c := by
  induction k with
  | zero => exact ⟨0 + (a + 1) * 1, fun X L l => le_trans (by
      rw [v562041]; push_cast; linarith [Nat.ceil_lt_add_one l]) (w596892 (t := X + L + 2) (le_add_of_nonneg_left (by positivity)) a 0 1)⟩
  | succ k ih =>
    obtain ⟨c, h⟩ := ih
    refine ⟨(7 + c) * (C + 6), fun X L l => ?_⟩
    have t : (2 : ℝ) ≤ X + L + 2 := le_add_of_nonneg_left (by positivity)
    have u := one_le_pow₀ (n := c) (one_le_two.trans t)
    have v := mul_le_mul_of_nonneg_right (w058720 t 7) (zero_le_one.trans u)
    rw [v562041, pow_mul, pow_add _ 7]
    push_cast at v ⊢
    exact pow_le_pow_left₀ (by positivity) (by linarith [h X L l]) _
end

section
variable {A κ κ' w976281 : Type} [Fintype κ] [Fintype κ'] [Fintype w976281] {X : Set A} {B B' : ℝ} {d d' : ℂ} {w w' v v' : ℕ}
  {a : A → κ → ℂ} {b : A → κ' → ℂ} {c : A → w976281 → ℂ}
theorem w292453 {f : A → ℂ} (h : v441415 X B w f b) (z : w134706 B' d) : v441415 X (B + B') w (fun x => d * f x) b :=
  (w255593 _ _ κ' _ _ B' _ 1 _ _ 0 one_pos h).2.2.2.1 d z
theorem w208948 (h : v033979 X B d w w' a b) (z : w134706 B' d') {B'' : ℝ} (l : B + B' ≤ B'') : v033979 X B'' (d' * d) w w' a b :=
  ⟨fun i => w339806 (w292453 (h.1 i) z) l fun _ _ => mul_assoc _ _ _, fun i => w339806 (w292453 (h.2 i) z) l fun _ _ => mul_assoc _ _ _⟩
theorem w782024 (h : v033979 X B d w w' a b) (l : B ≤ B') : v033979 X B' d w w' a b :=
  ⟨fun i => w339806 (h.1 i) l fun _ _ => rfl, fun i => w339806 (h.2 i) l fun _ _ => rfl⟩
theorem w476123 (h : v033979 X B d w w' a b) (v0 : 0 < v) : v033979 X (v * B) (d ^ v) (w * v) (w' * v) a b :=
  ⟨fun i => w339806 (w255593 _ _ κ _ _ 0 _ _ _ _ 0 v0 (h.1 i)).2.2.1 le_rfl fun _ _ => by rw [mul_pow, pow_mul],
    fun i => w339806 (w255593 _ _ κ _ _ 0 _ _ _ _ 0 v0 (h.2 i)).2.2.1 le_rfl fun _ _ => by rw [mul_pow, pow_mul]⟩
theorem w435160 (h : v033979 X B d w w' a b) {σ τ : A → ℂ} (e : ∀ x, σ x ^ w = τ x ^ w') :
    v033979 X B d w w' (fun x => σ x • a x) fun x => τ x • b x :=
  ⟨fun i => w339806 ((w255593 _ _ κ _ _ 0 _ _ _ _ 0 one_pos (h.1 i)).2.2.2.2 τ) le_rfl fun x _ => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, e, mul_left_comm], fun i => w339806
    ((w255593 _ _ κ _ _ 0 _ _ _ _ 0 one_pos (h.2 i)).2.2.2.2 σ) le_rfl fun x _ => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, e, mul_left_comm]⟩
theorem w755921 {f : A → ℂ} (h : v441415 X B w' (fun x => d * f x ^ w) b) (h' : ∀ i, v441415 X B v' (fun x => d' * b x i ^ v) c) (z : w134706 B d)
    (z' : w134706 B d') (v0 : 0 < v) (v1 : 0 < v') : v441415 X ((v + v' : ℕ) * B + (w + w' : ℕ) * B) (w' * v')
      (fun x => d ^ (v + v') * d' ^ (w + w') * f x ^ (w * v)) c :=
  w339806 (w292453 (w028082 (ρ := 1) (d := d') h (fun i => w339806 (h' i) le_rfl fun _ _ => by simp only [one_smul]) v0 v1)
    (W.w249835.mul (W.w249835.pow z v') (W.w249835.pow z' w))) (le_of_eq (by push_cast; ring)) fun _ _ => by ring
theorem w064513 (h : v033979 X B d w w' a b) (h' : v033979 X B d' v v' b c) (z : w134706 B d) (z' : w134706 B d') (w579066 : 0 < w) (w247127 : 0 < w')
    (v0 : 0 < v) (v1 : 0 < v') :
    v033979 X ((v + v' : ℕ) * B + (w + w' : ℕ) * B) (d ^ (v + v') * d' ^ (w + w')) (w * v) (w' * v') a c :=
  ⟨fun i => w755921 (h.1 i) h'.1 z z' v0 v1, fun i => mul_comm v w ▸ w339806 (w755921 (h'.2 i) h.2 z' z w247127 w579066)
    (le_of_eq (by push_cast; ring)) fun _ _ => by ring⟩
theorem w745798 (h : v033979 X B d w w' a b) (d0 : d ≠ 0) (w579066 : 0 < w) (w858269 : 0 ≤ B + w' * B') {x : A} (m : x ∈ X) (p : v413262 B' (b x)) :
    v413262 (B + w' * B') (a x) := by
  obtain ⟨n, s, s0, p⟩ := p
  obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w' * d) w579066
  refine ⟨fun o => ?_, t, ne_zero_pow w579066.ne' (e.trans_ne (mul_ne_zero (pow_ne_zero _ s0) d0)), fun i => w938261 w579066 w858269 (by
    rw [mul_pow, e, mul_assoc]; exact w046543 (w954638 (h.1 i) m) p)⟩
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have := (w954638 (h.2 i) m).2 (.refl ℂ)
  rw [o, show (RingEquiv.refl ℂ) ∘ (0 : κ → ℂ) = 0 from rfl, norm_zero, zero_pow w579066.ne', mul_zero] at this
  exact mul_ne_zero d0 (pow_ne_zero _ n) (norm_le_zero_iff.1 this)
omit [Fintype κ]
theorem w637979 {z : κ → ℂ} (h : v413262 B (d • z)) : v413262 B z := let ⟨n, s, s0, p⟩ := h
  ⟨right_ne_zero_of_smul n, s * d, mul_ne_zero s0 (left_ne_zero_of_smul n), fun i => by rw [mul_assoc]; exact p i⟩
theorem w017680 {z : κ → ℂ} (h : v413262 B z) (d0 : d ≠ 0) : v413262 B (d • z) := w637979 (d := d⁻¹) (by rwa [inv_smul_smul₀ d0])
end

variable {D₀ D E : w063846} {t : Fin 2 → w427199 D.n ℚ} {M M' B B' K K' N N' X X' w r : ℕ} {P P' : w295602 D.n ℝ → Prop} {z : w295602 D.n ℝ → Fin r → ℂ}
theorem w308493 {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {p : Matrix (Fin E.n) (Fin D.n) ℚ} (s : v699051 D) (a : w748115 D₀ D ι N X)
    (b : w748115 D E p N' X') : w748115 D₀ E (p * ι) (N' * N) X' := by
  refine ⟨v481606 b.1 a.1, ((rank_mul_le_right _ _).trans_eq a.2.1).antisymm ?_, fun x => by
    rw [Matrix.mul_assoc, a.2.2.1, ← Matrix.mul_assoc, b.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y m => w528135 p ι y ▸ b.2.2.2.1 _ (a.2.2.2.1 y m), b.2.2.2.2.1, fun v _ => w569026.w708367.gen b (fun ω o x =>
      (Submodule.mem_comap (f := ω.mulVecLin ∘ₗ p.mulVecLin)).1 (w569026.w708367.gen a (fun ω' o' x => Submodule.mem_comap.2 ?_) x)) v⟩
  · have := p.mulVecLin.finrank_range_add_finrank_ker
    rw [show Module.finrank ℚ (LinearMap.range p.mulVecLin) = D.n from b.2.1, Module.finrank_fin_fun, add_eq_left,
      Submodule.finrank_eq_zero, LinearMap.ker_eq_bot] at this
    refine a.2.1.symm.trans_le ?_
    rw [rank, rank, mulVecLin_mul, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective _ this _).finrank_eq.le
  · obtain ⟨ω₁, o₁, e⟩ := w569026.w708367.w810760 s b o'
    refine Submodule.subset_span ⟨ω * ω₁, x, fun u => by rw [mul_assoc, o₁ u, ← mul_assoc, o u, mul_assoc], ?_⟩
    show ω *ᵥ p *ᵥ ω' *ᵥ ι *ᵥ x = _
    rw [mulVec_mulVec _ p, e]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
theorem w582123 {α : w427199 D.n ℚ} (h : D.v463352 D α) (d : w921278 N α) (k : |(w825663 D.L ℤ).det| ≤ X) : w748115 D D α N X :=
  let ⟨_, p, _, e⟩ := d; ⟨d, h.1, h.2.2.1, h.2.2.2, k, (w189003 h p e).2.2.2.2.2⟩
theorem w312644 {a b c : ℕ} {α : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ} (p : 0 < N) (p' : 0 < N')
    (h : ∀ i j, (α i j).den ∣ N) (h' : ∀ i j, (β i j).den ∣ N') (i j) : ((α * β) i j).den ∣ N * N' := (w773418 (mul_pos p p')).2 (by
  rw [mul_apply, Finset.mul_sum, Nat.cast_mul]
  exact sum_mem fun l _ => mul_mul_mul_comm (N : ℚ) _ _ _ ▸ mul_mem ((w773418 p).1 (h i l)) ((w773418 p').1 (h' l j)))
theorem w808991 {η : Matrix (Fin D.n) (Fin E.n) ℚ} {a : w427199 E.n ℚ} (h : E.v463352 D η) (i : E.v463352 E a) : E.v463352 D (η * a) :=
  ⟨(rank_mul_eq_left_of_isUnit_det a η (Z.v080436.w823828 i)).trans h.1, h.2.1, fun x => by
    rw [Matrix.mul_assoc, i.2.2.1, ← Matrix.mul_assoc, h.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y m => (congrArg (· ∈ D.X) (w528135 η a y)).mpr (h.2.2.2 _ (i.2.2.2 y m))⟩

def w662836 (D : w063846) (t : Fin 2 → w427199 D.n ℚ) (B : ℕ) (y : w295602 D.n ℝ) : Prop := ∃ l, w925012 D B (t 0) l ∧ w039537 l y = y ∧ w467740 D B y
theorem w662836.mono {y} (h : w662836 D t B y) (l : B ≤ B') : w662836 D t B' y :=
  h.imp fun _ a => ⟨a.1.imp fun _ b => ⟨⟨b.1.1, b.1.2.1, w278755 b.1.2.2 l⟩, b.2⟩, a.2.1, w871686 a.2.2 l⟩
theorem w662836.v481252 {y a} (h : w662836 D t B y) (i : w300119 D N a) (k : |(w825663 D.L ℤ).det| ≤ X) (l : N * B ≤ B') (l' : B * (X * N) ^ 2 * N ≤ B') :
    w662836 D t B' (w039537 a y) := by
  obtain ⟨f, ⟨α, b, e⟩, e', s⟩ := h
  have u := Z.v080436.w823828 i.1
  exact ⟨a * f * a⁻¹, ⟨a * α, ⟨w569026.w708367.w846888 i.1 b.1, (congrArg (· ∈ W.w997872 D) (show w093127 (a * α) = w093127 a * w093127 α from
    Matrix.map_mul (f := Rat.castHom ℝ))).mpr (((w926680.A.v424036 D).2.2.1 _ i.2.1).2.2 _ b.2.1), w278755 (v481606 i.2.2 b.2.2) l⟩, by
      rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_assoc, e, mul_assoc]⟩, by
    rw [← w528135, nonsing_inv_mul_cancel_right _ _ u, w528135, e'],
    w871686 (w569026.w708367.w626678 i.1 i.2.2 (w569026.w708367.v532646 i.1 k i.2.2) s) l'⟩
def w117227 (D : w063846) (t : Fin 2 → w427199 D.n ℚ) (M B K : ℕ) (P : w295602 D.n ℝ → Prop) : Prop :=
  ∃ k ≤ K, ∃ v, D.w387038 M k v ∧ (∃ y ∈ D.X, v y ≠ 0) ∧ ∀ y, w662836 D t B y → v y ≠ 0 → P y
theorem w117227.v817128 (h : w117227 D t M B K P) (d : M ∣ M') (l : B' ≤ B) (l' : K ≤ K') (i : ∀ y ∈ D.X, P y → P' y) : w117227 D t M' B' K' P' :=
  let ⟨k, a, v, b⟩ := h
  ⟨k, a.trans l', v, w414554 b.1 d, b.2.1, fun y o n => i y o.choose_spec.2.2.1.1 (b.2.2 y (o.mono l) n)⟩
theorem w979629 (w059037 : w363655) {f g : w295602 D.n ℝ → ℂ} (h : D.w750543 f) (h' : D.w750543 g) (n : ∃ y ∈ D.X, g y ≠ 0) (e : ∀ y ∈ D.X, f y * g y = 0) :
    ∀ y ∈ D.X, f y = 0 := let ⟨_, b⟩ := (w059037 D).1; let ⟨_, c⟩ := ex w059037 b; let ⟨y, m, n⟩ := n
  (c.w979629 h h' e).resolve_right fun o => n (o y m)
theorem w117227.v873474 (w059037 : w363655) (h : w117227 D t M B K P) (h' : w117227 D t M B K' P') : w117227 D t M B (K + K') fun y => P y ∧ P' y := by
  obtain ⟨k, l, v, f, ⟨y, m, n⟩, p⟩ := h
  obtain ⟨k', l', v', f', n', p'⟩ := h'
  refine ⟨_, add_le_add l l', _, w186267 f f', ?_, fun y o n => ⟨p y o (left_ne_zero_of_mul n), p' y o (right_ne_zero_of_mul n)⟩⟩
  by_contra! o
  exact n (w979629 w059037 f.1.1 f'.1.1 n' o y m)
def w328365 (D : w063846) (M w : ℕ) {r : ℕ} (z : w295602 D.n ℝ → Fin r → ℂ) : Prop :=
  LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.w387038 M w) z
theorem w328365.iff (h : w328365 D M w z) (f) : D.w387038 M w f ↔ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ z y :=
  ⟨h.2.2 f, fun ⟨a, e⟩ => w212795 (w249380 Finset.univ fun i _ => w793679 (a i) (h.2.1 i)) e⟩
theorem w764517 {S} (h : w241030 D M K S) (l : K' ≤ K) : w241030 D M K' S := ⟨h.1, fun k q => h.2 k (q.trans l)⟩
theorem w082755 {β lam} {H H' : ℝ} (h : w156585 D M w z β lam K H) (l : K' ≤ K) (l' : H ≤ H') : w156585 D M w z β lam K' H' :=
  ⟨h.1, h.2.1, h.2.2.imp fun _ a => ⟨w764517 a.1 l, fun y m => (a.2 y m).imp fun _ b =>
    ⟨b.1, fun i => W.w249835.mono (b.2.1 i) l', fun J => W.w249835.mono (b.2.2 J) l'⟩⟩⟩
open MvPolynomial W in
theorem w010823 {β cd} (c : w688233 D β cd) {s : w295602 D.n ℝ → Fin (v426578 D + 1) → ℂ} (h : ∀ j, D.w750543 (s · j)) : D.w750543 (v778588 D β s) := by
  have : v778588 D β s = ∑ τ : Equiv.Perm (Fin (v426578 D + 1)), ((Equiv.Perm.sign τ : ℤ) : _ → ℂ) *
      ∏ i, (Fin.cons (s · (τ i)) fun a => v592540 D (β a) (s · (τ i)) : Fin (v426578 D + 1) → _ → ℂ) i := funext fun y => by
    rw [v778588, det_apply', Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Pi.mul_apply, Finset.prod_apply]
    refine congrArg₂ _ rfl (Finset.prod_congr rfl fun i _ => ?_)
    cases i using Fin.cases <;> rfl
  rw [this]
  refine (v549765 D).sum_mem fun τ _ => (v549765 D).mul_mem (intCast_mem _ _) ((v549765 D).prod_mem fun i _ => ?_)
  cases i using Fin.cases
  exacts [h _, c.w237910 (h _) _]
open MvPolynomial W in
theorem w938536 {β cd y} (c : w688233 D β cd) {s : w295602 D.n ℝ → Fin (v426578 D + 1) → ℂ} (h : ∀ j, D.w750543 (s · j)) (hy : y ∈ D.X) (h0 : v778588 D β s y ≠ 0) : v658437 D.X s := by
  intro n
  induction n with
  | zero =>
    intro P hP e
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP.totalDegree_le)] at e ⊢
    rw [← eval_C (f := s y) (P.coeff 0), e y hy, map_zero]
  | succ n ih =>
    intro P hP e
    have h1 : ∀ j, pderiv j P = 0 := fun j => ih _ hP.pderiv ((c.w979629 (w010823 c h) (w690205 (RingHom.id ℂ) h _) fun x hx => by
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun hw => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hw
        (v := fun j => eval (s x) (pderiv j P)) (funext fun a => ?_)) j)
      cases a using Fin.cases with
      | zero => simpa [vecMul, dotProduct, e x hx, mul_comm] using congrArg (eval (s x)) hP.sum_X_mul_pderiv
      | succ a => exact (c.w650717 h P hx a).symm.trans ((c.w215410 e hx a).trans (deriv_const _ _))).resolve_left
        fun e => h0 (e y hy))
    have h2 := hP.sum_X_mul_pderiv
    simp only [h1, mul_zero, Finset.sum_const_zero] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left n.succ_ne_zero
theorem w781930 (w059037 : w363655) {Δ} (h : v200799 D M w z Δ) : ∃ I : Fin (W.v426578 D + 1) → _, W.v658437 D.X fun y => z y ∘ I :=
  let ⟨β, b⟩ := (w059037 D).1; let ⟨_, c⟩ := ex w059037 b
  (h.w729444 β b _ w964983.P.w350410).imp fun I n => w938536 c (fun j => (h.w357546 (I j)).1.1) w964983.P.w350410 n

end w581521.w632733.T

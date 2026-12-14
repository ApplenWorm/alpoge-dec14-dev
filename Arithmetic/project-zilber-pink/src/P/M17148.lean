import P.M10375
import P.M69088
import P.M13236
import P.M39966
import P.M13423

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.B
open Matrix w063846 K
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (w954675)
open Lie (v298013)
open w692049 (v080436 w277309)
open w933418 (w940399 v159054 v083616)
open E.w344946 (v325187 w327887)
variable {D : w063846} {p d M N : ℕ} {α : w427199 D.n ℚ} {a b k τ τ' : w427199 D.n (w119390 p)} {q q' : w661628 p} {r : ℝ}

def w606405 : Prop := w632955 fun {D _ p _} _ _ => w149144 D p

theorem w468747 (h : D.Hom D α) (d : α.det ≠ 0) : D.Hom D α⁻¹ := ⟨w954675.v308409 h.1 (mul_nonsing_inv _ d.isUnit), fun y m => by
  obtain ⟨x, m', rfl⟩ := (L.w984431 ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.isUnit)).trans (Fintype.card_fin _), rfl, h⟩).2 m
  exact Set.mem_of_eq_of_mem ((w354353 _ _ x).symm.trans (by rw [nonsing_inv_mul _ d.isUnit, w221738])) m'⟩
theorem w983700 (h : w153377 q r a) (w575353 : 0 ≤ r) (i) : w153377 q r (ad D.L _ (a *ᵥ Pi.single i 1)) := fun j k => by
  rw [mulVec_single_one, ad, Matrix.sum_apply, Finset.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg w575353 fun l _ => (norm_mul _ _).trans_le
    ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (h l i))
theorem w643039 (h : w153377 q r (a - 1)) (w575353 : 0 ≤ r) (r1 : r < 1) (e : b * a = 1) : w153377 q 1 b := fun i j => by
  haveI : Nonempty (Fin D.n × Fin D.n) := ⟨(i, j)⟩
  obtain ⟨x, hx⟩ := Finite.exists_max fun x : Fin D.n × Fin D.n => ‖b x.1 x.2 q‖
  have := (w701782.mono (le_max_left _ _)).add ((w153377.mul (a := b) (fun i j => hx (i, j)) h (norm_nonneg _) w575353).v480196.mono (le_max_right _ _)) x.1 x.2
  rw [mul_sub, e, mul_one, neg_sub, add_sub_cancel] at this
  refine (hx (i, j)).trans ((le_max_iff.1 this).elim id fun c => ?_)
  nlinarith [norm_nonneg (b x.1 x.2 q)]
theorem w039603 (h : 0 < N) : w929197 1 ((N : w119390 p) • a) 0 ↔ ∀ q, w153377 q ‖(N : ℚ_[q.1.1])‖⁻¹ a :=
  w396064.trans (forall₃_congr fun q i j => by rw [← mul_one ‖_‖⁻¹, le_inv_mul_iff₀ (w252948 q h), ← norm_mul]; rfl)
theorem w818611 (hp : p.Prime) {A B : w427199 D.n ℤ} (h : w217210 M A B) : w929197 M (w342685 p (w277309 A)) (w342685 p (w277309 B)) := by
  choose Z w512847 using h
  exact w480588 hp ⟨0, of Z, Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (w512847 i j)
    simpa [w277309] using this⟩
theorem w043705 (e : Loc p) (x : ℂ) : e.v.ν x < 1 ↔ e.w.V.valuation x < 1 := by
  by_cases z : x = 0
  · simp [z]
  rw [← not_le, ← not_le, ← inv_le_one₀ (e.v.ν.pos z), ← inv_le_one₀ (e.w.V.valuation.pos_iff.2 z), ← map_inv₀, ← map_inv₀,
    e.w.V.valuation_le_one_iff, e.w285451]
theorem w007366 (e : Loc p) : e.w.w612089 e.v.σ := fun x m => (w043705 e _).1 ((e.v.fr x).2 ((e.w285451 x).1 m))

def ψ (q : w661628 p) : w119390 p →+* PadicAlgCl q.1.1 := (algebraMap _ _).comp (Pi.evalRingHom _ q)
variable (D) in
def w164460 (q : w661628 p) : Submonoid (w427199 D.n (w119390 p)) := (U D.L _).comap (ψ q).mapMatrix
theorem w014646 : w342685 p α ∈ w164460 D q ↔ v083616 α ∈ U D.L ℂ := by
  obtain ⟨ι⟩ := E.w628956.w332316 q.1.1
  have e : (ψ q).mapMatrix (w342685 p α) = α.map Rat.cast := Matrix.ext fun _ _ => map_ratCast (algebraMap ℚ_[q.1.1] _) _
  rw [w164460, Submonoid.mem_comap, e]
  exact ⟨fun h => Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => (map_ratCast ι.symm _).symm) (w676020 ι.symm.toRingHom h),
    fun h => Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => (map_ratCast ι _).symm) (w676020 ι.toRingHom h)⟩
theorem w378865 (h : b ∈ w164460 D q) (h' : a * b ∈ w164460 D q) : a ∈ w164460 D q := w448523 h (map_mul (ψ q).mapMatrix a b ▸ h')

theorem w344779 (q : w661628 p) : ∃ χ : w119390 p →+* ℂ, ∀ a, χ.mapMatrix a ∈ U D.L ℂ → a ∈ w164460 D q :=
  let ⟨ι⟩ := E.w628956.w332316 q.1.1
  ⟨ι.symm.toRingHom.comp (ψ q), fun a h => show (ψ q).mapMatrix a ∈ U D.L _ from Set.mem_of_eq_of_mem
    (Matrix.ext fun _ _ => (ι.apply_symm_apply _).symm) (w676020 ι.toRingHom h)⟩
theorem v498322 (w255345 : w753542) (w292208 : w983227) {C : D.v410370} (g : w837581 D C) : ∃ N, 0 < N ∧ ∀ (p : ℕ) (q : w661628 p),
    (∀ a, v298013 D.L a → a ^ N ∈ w164460 D q) ∧ ∃ cl : w427199 D.n (w119390 p) → Fin N, ∀ a b, v298013 D.L a → v298013 D.L b → cl a = cl b → a * b⁻¹ ∈ w164460 D q := by
  obtain ⟨σ, ⟨P, hP⟩, -, e, -⟩ := g.w763651
  rw [← hP] at e
  obtain ⟨N, w314287, h1, cl, h2⟩ := w292208 _ _ _ σ
  refine ⟨N, w314287, fun p q => ?_⟩
  obtain ⟨χ, hχ⟩ := w344779 (D := D) q
  obtain ⟨f, hf⟩ : ∃ f : w427199 D.n (w119390 p) →+* w427199 D.n ℂ, ∀ a, P.1 * f a = χ.mapMatrix a * P.1 :=
    ⟨(w391106 P.inv_mul P.mul_inv).comp χ.mapMatrix, fun a => (congrArg _ (mul_assoc _ _ _)).trans (P.mul_inv_cancel_left _)⟩
  have a1 : ∀ a, v298013 D.L a → v298013 g.H₀.L (f a) := fun a h => ⟨h.1.map f, fun x => P.isUnit.mul_left_cancel (by
    rw [← mul_assoc, hf, mul_assoc, e, ← mul_assoc, ← mul_assoc, e, mulVec_mulVec, hf, mul_assoc _ P.1, hf, ← mulVec_mulVec,
      ← mul_assoc]
    exact congrArg (· * _) (w883293 χ h.2 _))⟩
  have a2 : ∀ a, f a ∈ w476069.G g.H₀ ⊤ ⊤ → a ∈ w164460 D q := fun a h => let ⟨_, m, k⟩ := w214139 P.mul_inv e (w131021 w255345 σ h)
    hχ a (Set.mem_of_eq_of_mem (P.isUnit.mul_right_cancel ((hf a).symm.trans k)) m)
  refine ⟨fun a h => a2 _ (by rw [map_pow]; exact (h1 _ (a1 a h)).1), fun a => cl (f a), fun a b h h' k => a2 _ ?_⟩
  rw [map_mul, ← inv_eq_right_inv (show f b * f b⁻¹ = 1 by
    rw [← map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h'.1), map_one])]
  exact h2 _ _ (a1 a h) (a1 b h') k

def w138673 (q : w661628 p) (u : w427199 D.n ℚ_[q.1.1]) (τ : w427199 D.n (w119390 p)) : Prop := τ.map (· q) = u ∧ ∀ q', q' ≠ q → τ.map (· q') = 1
theorem w328476 (q : w661628 p) : (1 : w427199 D.n (w119390 p)).map (· q) = 1 := map_one (Pi.evalRingHom _ q).mapMatrix
theorem w254328 (q : w661628 p) : (a * b).map (· q) = a.map (· q) * b.map (· q) := Matrix.map_mul (f := Pi.evalRingHom _ q)
theorem w138673.mul {u u'} (h : w138673 q u τ) (h' : w138673 q u' τ') : w138673 q (u * u') (τ * τ') :=
  ⟨by rw [w254328, h.1, h'.1], fun q' n => by rw [w254328, h.2 q' n, h'.2 q' n, mul_one]⟩
theorem w509835 (u : w427199 D.n ℚ_[q.1.1]) : ∃ τ, w138673 q u τ := by
  classical
  exact ⟨of fun i j => Function.update ((1 : w427199 D.n (w119390 p)) i j) q (u i j), Matrix.ext fun _ _ => Function.update_self _ _ _,
    fun q' n => (Matrix.ext fun _ _ => Function.update_of_ne n _ _).trans (w328476 q')⟩
theorem w957611 (h : τ.map (· q) = 1) (w575353 : 0 ≤ r) : w153377 q r (τ - 1) := fun i j =>
  (norm_eq_zero.2 (sub_eq_zero.2 (congrFun₂ (h.trans (w328476 q).symm) i j))).trans_le w575353

variable [Fact p.Prime]
theorem w905408 (h : a ∈ w234091 D p) (j : ℕ) : a ^ j ∈ w234091 D p := by
  induction j with
  | zero => rw [pow_zero]; exact w676386 w290344
  | succ j ih => rw [pow_succ]; exact w893178 ih h
theorem w756070 (w292208 : w983227) {C : D.v410370} (e : w579524 D C p) (h : v083616 α ∈ U D.L ℂ) {c : w933418.w289150 e.w C e.s M} {x y E} (on : c.w662836 x y E) :
    ∃ g ∈ w476069.G e.H ⊤ (⊤ : Subring ℂ), E * v083616 α = g * E := by
  have g2 : U e.s.L ℂ ≤ w476069.G e.H ⊤ ⊤ := e.hH.2.1 ▸ w847157 w292208 e.hH.1
  obtain ⟨f1, f2, -⟩ := (c.fr x y E on).2.1
  obtain ⟨S, s1, -⟩ := w404988 (L.w084195 D.mem) (e.hH.2.1 ▸ e.hH.1.w825663) f1 f2
  exact (w214139 s1 f2 h).imp fun _ v => ⟨g2 v.1, v.2⟩
theorem w403020 {C : D.v410370} (e : w579524 D C p) {y} (h : y ∈ D.X) : ∃ y' u, C.w180751 e.v.σ y y' u ∧
    w810138.w478944 (fun i => e.v.σ (C.θ 3 y i)) (C.θ 3 y') :=
  let ⟨a, b⟩ := C.ex 3 _ three_pos dvd_rfl (e.w883369.fix _ (.inl (w007366 e.toLoc))).1
  let ⟨y', u, m, c⟩ := a y h
  ⟨y', u, m, (b _ _ _ m c).2.2⟩
variable (h3 : 3 < p)
include h3
theorem w606218 (h : a ∈ w234091 D p) : v298013 D.L a := by
  refine ⟨⟨⟨a, _, w282462 h3 h, w994853 h3 h⟩, rfl⟩, ?_⟩
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  refine w954675.mul (w883293 (w626589 p) h1.2.1.1) (w033987 fun i => w773678 v387606 h3 fun M l => w206640.2 fun q => ?_)
  obtain ⟨γ, g, e⟩ := h2 M l.1 l.2.2
  replace e := w206640.1 e q
  have a1 := e.symm.w040872 (w238908 (norm_nonneg _)) (norm_nonneg _) (w866055 h2) (w983700 w701782 one_pos.le i)
  have a2 := w983700 e (norm_nonneg _) i
  rw [one_mulVec, show w342685 p (w430843 γ) * _ = _ from w883293 (w626589 p) (w316940 g).2.1.1 _] at a1
  rw [sub_mulVec, L.w550753] at a2
  exact a1.trans (a2.w040872 e (norm_nonneg _) (w983700 (w719297 γ) one_pos.le i) (w866055 h2))
theorem w026191 (i : τ * τ' = 1) (h : ∀ M, 0 < M → ∃ d α, Nat.Coprime d p ∧ w940399 D D d α ∧ w929197 M (τ' * w342685 p α) 1 ∧
    ∀ q, w153377 q 1 (w342685 p α⁻¹ * τ)) : τ ∈ w234091 D p := by
  obtain ⟨d₀, α₀, c₀, a1, a2, a3⟩ := h 3 three_pos
  have e : ∀ x y : w427199 D.n (w119390 p), x * τ * (τ' * y) = x * y := fun x y => by rw [mul_assoc, ← mul_assoc τ, i, one_mul]
  refine ⟨_, _, w342685 p α₀⁻¹ * τ, a1, by rw [← mul_assoc, w735497 a1, one_mul], fun M m c => ?_⟩
  obtain ⟨d, α, c₁, w747348, w583709, w462446⟩ := h (3 * M) (by positivity)
  have t : ∀ q : w661628 p, w153377 q ‖((3 * M : ℕ) : ℚ_[q.1.1])‖ (w342685 p (α₀⁻¹ * α) - w342685 p α₀⁻¹ * τ) := fun q => by
    have := (w238908 (norm_nonneg _)).w040872 (w206640.1 w583709 q) (norm_nonneg _) (a3 q) w701782
    rwa [e, mul_one, ← w439922] at this
  have k := w138600 (w991288 a1) w747348
  obtain ⟨γ, g, e'⟩ := w728312 k (c₀.mul_left c₁) three_pos (w915672 h3) ⟨w803180 k, w206640.2 fun q => ((t q).mono
    (w631263 q (dvd_mul_right _ _))).trans (w291191 (w206640.1 a2 q) (norm_nonneg _) ((e _ _).trans (w753809 a1)) (mul_one 1) (a3 q) w701782),
    w396064.2 fun q => by
      rw [w439922, Matrix.mul_inv_rev, w803080 w747348, inv_eq_left_inv (w735497 a1), ← e]
      exact (w462446 q).w078504 ((w206640.1 a2 q).w471698 (w968726 q 3) w701782)⟩
  exact ⟨γ, g, w206640.2 fun q => e' ▸ (t q).mono (w631263 q (dvd_mul_left _ _))⟩
theorem w329327 (w110666 : E.w416950) (w597550 : E.w102596 D) {u : w427199 D.n ℚ_[q.1.1]} (h : u ∈ U D.L _) : ∃ τ ∈ w234091 D p, w138673 q u τ := by
  refine w701117 (P := fun u => ∃ τ ∈ w234091 D p, w138673 q u τ) ⟨1, w676386 w290344, w328476 q, fun q' _ => w328476 q'⟩ (fun Z z => ?_)
    (fun _ _ _ _ ⟨τ, a, b⟩ ⟨τ', a', b'⟩ => ⟨_, w893178 a a', b.mul b'⟩) h
  obtain ⟨τ, t⟩ := w509835 (exp (ad D.L _ Z))
  obtain ⟨τ', t'⟩ := w509835 (exp (-ad D.L _ Z))
  have i : τ * τ' = 1 := w773678 v387606 h3 fun M _ => w206640.2 fun q' => w957611 (by
    by_cases c : q' = q
    exacts [c ▸ (t.mul t').1.trans z.exp_mul_exp_neg_self, (t.mul t').2 q' c]) (norm_nonneg _)
  obtain ⟨B, w858269, hB⟩ := (Set.finite_range fun x : Fin D.n × Fin D.n => τ' x.1 x.2 q).isBounded.exists_pos_norm_le
  refine ⟨τ, w026191 h3 i fun M m => ?_, t⟩
  obtain ⟨M', m', c', -, n'⟩ := v804236 q.1.2 m
  have o := w252948 q (Nat.mul_pos m q.1.2.pos)
  obtain ⟨α, ⟨a1, ⟨j, a2, a3, A, A', w560602, w531508⟩, w142267⟩, a7⟩ := w110666 D q.1.1 M' Z w597550 m' c' z _ (div_pos o w858269)
  have k := w991203.2 ⟨a2, mul_nonsing_inv _ a3.isUnit, a1, w468747 a1 a3, ⟨A, w560602⟩, A', w531508⟩
  have s : w153377 q ‖((M * q.1.1 : ℕ) : ℚ_[q.1.1])‖ (τ' * w342685 p α - 1) := by
    rw [← mul_div_cancel₀ ‖_‖ w858269.ne', ← mul_eq_one_comm.1 i, ← mul_sub]
    rw [← t.1] at a7
    exact w153377.mul (fun i j => hB _ ⟨(i, j), rfl⟩) (fun i j => (a7 i j).le) w858269.le (div_pos o w858269).le
  refine ⟨_, α, w073250 v387606 q j, k, w206640.2 fun q' => ?_, fun q' => ?_⟩ <;> by_cases c : q' = q
  · exact c ▸ s.mono (w631263 q (dvd_mul_right _ _))
  · have := (w957611 (t'.2 q' c) (norm_nonneg _)).w040872 (b := w342685 p α) (b' := w342685 p 1) (fun i j => (w480588 q.1.2 w142267 i j ⟨q'.1, fun e =>
      c (Subtype.ext (Subtype.ext e))⟩).trans_eq (n' _)) (norm_nonneg _) ((w957611 (t'.2 q' c) le_rfl).w471698 one_pos.le w701782)
      (by rw [w410623]; exact w701782)
    rwa [w410623, mul_one] at this
  · exact c ▸ w643039 s o.le ((w631263 q (dvd_mul_left _ _)).trans_lt Padic.norm_p_lt_one) (by
      rw [mul_assoc, ← mul_assoc τ, i, one_mul, w753809 k])
  · exact ((w228848 (w991288 k)).mono (by
      rw [Nat.cast_pow, norm_pow, w951349 q.1.2 ⟨q'.1, fun e => c (Subtype.ext (Subtype.ext e))⟩, one_pow, inv_one])).w078504
      ((w957611 (t.2 q' c) le_rfl).w471698 one_pos.le w701782)
theorem w231073 {C : D.v410370} (e : w579524 D C p) {y y' u} (h : C.w180751 e.v.σ y y' u) : ∃ u' ∈ w784683 D p 3, w977758 u u' := by
  obtain ⟨u', l⟩ := v054060 v387606 (fun M => w342685 p (w277309 (u M))) fun M M' m _ d => w818611 v387606 ((C.wf _ _ _ _ h).2.2.2.1 M M' m d)
  obtain ⟨⟨j, d1⟩, -, d2, -⟩ := e.w883369.w698839
  have k := w295128 d1 d2
  have : u' * (w342685 p e.δ)⁻¹ ∈ w056596 D p := fun M m c => by
    obtain ⟨_, -, a⟩ := C.lin (3 * M) _ _ _ _ (by positivity) (dvd_mul_right _ _) h
    obtain ⟨x', v, a1, a2⟩ := (a D.y₀ e.w641148.1.1).1
    obtain ⟨γ, g, -, b, -⟩ := e.w883369.w602365.1 _ _ _ (w007366 e.toLoc) a1 M 0 c
    refine ⟨γ, g, w206640.2 fun q => ?_⟩
    have := ((((w206640.1 (w480588 v387606 b) q).trans (w206640.1 (w818611 v387606 a2) q)).trans (w206640.1 (l _ (by positivity)
      ((w915672 h3).mul_left c)) q)).mono (w631263 q (dvd_mul_left M 3))).mul (w396064.1 k.2.2 q) (norm_nonneg _) one_pos.le
    rwa [mul_one, sub_mul, w439922, mul_assoc, w282462 h3 k.1, mul_one] at this
  have m := w459576 (w558873 h3 this) k
  rw [mul_assoc, w994853 h3 k.1, mul_one] at m
  exact ⟨u', m, l⟩
omit h3 in
theorem w822040 : w604465 := fun D C _ _ => ⟨3, three_pos, fun p _ e _ h3 f => by
  induction f with
  | zero =>
    intro y y' u h
    obtain ⟨γ, g, -, k⟩ := (C.one y (C.wf _ _ _ _ h).1 y' u).1 h
    exact ⟨_, w558873 h3 (w859955 g), fun M m _ => w818611 v387606 (k M m)⟩
  | succ f ih =>
    intro y y' u h
    obtain ⟨y₁, v, m, -⟩ := w403020 e (C.wf _ _ _ _ h).1
    obtain ⟨v', m', k⟩ := C.inv _ _ _ _ m
    have t := C.mul _ _ _ _ _ _ _ m' h
    rw [show e.v.σ.symm.trans (e.v.σ ^ (f + 1)) = e.v.σ ^ f from mul_inv_eq_of_eq_mul (pow_succ _ _)] at t
    obtain ⟨a, a1, a2⟩ := ih _ _ _ t
    obtain ⟨b, w747348, w583709⟩ := w231073 h3 e m
    refine ⟨a * b, w459576 a1 w747348, fun M m c => w206640.2 fun q => w153377.trans ?_ ((w206640.1 (a2 M m c) q).w040872
      (w206640.1 (w583709 M m c) q) (norm_nonneg _) (w688415 _) (w367226 w747348))⟩
    have := (w206640.1 (w818611 v387606 (L.w204442 (u M) (k M m))) q).symm
    rwa [mul_one, ← mul_assoc, w418333, w439922] at this⟩

variable (w874362 : w476069.w334230) (w255345 : w753542)
include w874362 w255345
theorem w431263 (h : a ∈ w234091 D p) {j : ℕ} (l : 1 < j * (q.1.1 - 1)) (e : w153377 q (‖(q.1.1 : ℚ_[q.1.1])‖ ^ j) (a - 1)) : a ∈ w164460 D q := by
  have n1 := Padic.norm_p_lt_one (p := q.1.1)
  refine w305471 w874362 w255345 (L.w084195 D.mem) (w468587 (ψ q) (w606218 h3 h)) (pow_nonneg (w252948 q q.1.2.pos).le j) (fun s t => ?_) fun i j => ?_
  · rw [← Nat.cast_succ, ← map_natCast (algebraMap ℚ_[q.1.1] (PadicAlgCl q.1.1)), norm_algebraMap', ← pow_mul]
    by_cases c : q.1.1 = s + 1
    · obtain rfl := Nat.sub_eq_of_eq_add c
      exact (pow_lt_self_of_lt_one₀ (w252948 q q.1.2.pos) n1 l).trans_eq (congrArg (fun m : ℕ => ‖(m : ℚ_[q.1.1])‖) c)
    · exact (pow_lt_one₀ (norm_nonneg _) n1 (mul_ne_zero (left_ne_zero_of_mul l.ne_bot)
        (Nat.succ_ne_succ_iff.1 t.ne_one))).trans_eq (w951349 t ⟨q.1, c⟩).symm
  · rw [← map_one (ψ q).mapMatrix]
    exact ((congrArg norm (map_sub (algebraMap ℚ_[q.1.1] _) _ _).symm).trans (norm_algebraMap' _ _)).trans_le (e i j)
theorem w986572 (h : k ∈ w784683 D p 3) : k ∈ w164460 D ⟨⟨3, Nat.prime_three⟩, h3.ne⟩ :=
  w431263 h3 w874362 w255345 h.1 (j := 1) one_lt_two (by rw [pow_one]; exact w206640.1 h.2.1 _)
theorem w789185 (h : k ∈ w056596 D p) : k ∈ w164460 D q := by
  obtain ⟨γ, g, e⟩ := h _ (pow_pos q.1.2.pos 2) (w073250 v387606 q 2)
  have := mul_mem (w014646.2 (w014646.1 (w986572 h3 w874362 w255345 (w558873 h3 (w859955 g))))) (w431263 h3 w874362 w255345 (q := q) (j := 2)
    (w893178 (w803180 (w991288 (w316940 g))) (w676386 h)) (by have := q.1.2.two_le; omega) (by
      rw [← w753809 (w316940 g), ← mul_sub, ← norm_pow, ← Nat.cast_pow, w002485, ← one_mul ‖_‖]
      exact (w719297 _).mul (w206640.1 e q).symm one_pos.le (norm_nonneg _)))
  rwa [← mul_assoc, w735497 (w316940 g), one_mul] at this
theorem w924129 (h : k ∈ w784683 D p 3) : k ∈ w164460 D q := by
  have := w986572 h3 w874362 w255345 h
  obtain ⟨_, α, k, -, rfl, h2⟩ := h.1
  exact mul_mem (w014646.2 (w014646.1 (w378865 (w789185 h3 w874362 w255345 h2) this))) (w789185 h3 w874362 w255345 h2)
theorem w430926 (w292208 : w983227) (w597550 : E.w102596 D) {C : D.v410370} (e : w579524 D C p) (q : w661628 p) : a ∈ e.w611110 ↔ a ∈ w234091 D p ∧ a ∈ w164460 D q := by
  have hk : (w825663 e.s.L ℚ).det ≠ 0 := e.hH.2.1 ▸ e.hH.1.w825663
  have g1 : w476069.G e.H ⊤ ⊤ ≤ U e.s.L ℂ := e.hH.2.1 ▸ w131021 w255345 e.hH.1
  constructor
  · rintro ⟨d, α, k, w456038, a1, rfl, h⟩
    refine ⟨w893178 (w803180 a1) w456038.1, mul_mem (w014646.2 ?_) (w924129 h3 w874362 w255345 w456038)⟩
    obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := e.w883369.w602365.2
    obtain ⟨c, m, x, E, on⟩ := e.w369873.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
    obtain ⟨g, m', eg⟩ := h c m x _ E on
    obtain ⟨f1, f2, w207706, -⟩ := (c.fr x _ E on).2.1
    obtain ⟨S, s1, s2, w624511⟩ := w404988 (L.w084195 D.mem) hk f1 f2
    have w886459 : ∀ x, S * ad e.s.L ℂ x = ad D.L ℂ (S *ᵥ x) * S := fun x => by rw [w624511, Matrix.mul_assoc, s1, Matrix.mul_one]
    obtain ⟨v, v1, v2⟩ := w835974 (W := S) (fun x ⟨k, z⟩ => ⟨⟨k + 1, by
      rw [pow_succ, congrArg (_ * ·) (w624511 x), ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← w975880 (w886459 x), z, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.zero_mul]⟩, w886459 x⟩) (g1 m')
    have c1 : S * E ∈ v325187 D.L ℂ := w327887.2 fun x => by rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc]
    have z : E * (1 - S * E) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, s1, Matrix.one_mul, Matrix.mul_one, sub_self]
    exact w241278 w597550 (w009972 := 1 - S * E) (fun x => (w207706 _).1 (by rw [mulVec_mulVec, z, zero_mulVec])) ⟨sub_mem (one_mem _) c1, by
      rw [sub_mul, one_mul, Matrix.mul_assoc, z, Matrix.mul_zero, sub_zero], v, v1, by
      rw [sub_sub_cancel, w164677 c1 v1, Matrix.mul_assoc, eg, ← Matrix.mul_assoc, v2, Matrix.mul_assoc]⟩
  · rintro ⟨⟨d, α, k, a1, rfl, w456038⟩, h⟩
    exact ⟨d, α, k, w558873 h3 w456038, a1, rfl, fun _ _ _ _ _ => w756070 w292208 e (w014646.1 (w378865 (w789185 h3 w874362 w255345 w456038) h))⟩
omit h3

theorem w303724 (w292208 : w983227) : w632955 fun {D _ p _} e _ => ∀ d α, w940399 D D d α → w342685 p α ∈ w784683 D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.w662836 x y E →
    ∃ g ∈ w476069.G e.H ⊤ (⊤ : Subring ℂ), E * v083616 α = g * E := fun _ _ _ _ =>
  ⟨3, three_pos, fun _ _ e _ h3 _ _ _ m _ _ _ _ _ => w756070 w292208 e (w014646.1 (w986572 h3 w874362 w255345 m))⟩

theorem w857745 (w292208 : w983227) (w763651 : w937554) : w260610 := fun D _ g s => by
  obtain ⟨N, w314287, h⟩ := v498322 w255345 w292208 g
  refine ⟨N * 3, by positivity, fun p _ e _ l => ?_⟩
  have h3 : 3 < p := by omega
  have k := fun q a => w430926 (a := a) h3 w874362 w255345 w292208 (w763651 D _ s g.w641148).1 e q
  exact ⟨fun a m q => ((k q a).1 m).2, fun a m => ⟨w606218 h3 m, (k (w268028 p).some _).2 ⟨w905408 m _, by
    rw [pow_mul]; exact pow_mem ((h p _).1 a (w606218 h3 m)) 3⟩⟩⟩

theorem v453658 (w292208 : w983227) (w763651 : w937554) (w110666 : E.w416950) (w840255 : w606405) : w993993 := fun D C g s => by
  obtain ⟨c, c0, hc⟩ := w255345 _ D.L (L.w084195 D.mem)
  obtain ⟨c', -, w840255⟩ := w840255 D C g s
  have w597550 := (w763651 D _ s g.w641148).1
  refine ⟨(c' + 3) * c, by positivity, fun p _ e eg l => ?_⟩
  replace l := (Nat.le_mul_of_pos_right _ c0).trans_lt l
  have h3 : 3 < p := by omega
  have gi := fun q a => w430926 (a := a) h3 w874362 w255345 w292208 w597550 e q
  obtain ⟨q⟩ := w268028 p
  refine ⟨?_, fun a m => ((gi q a).1 m).1, fun a m => ⟨?_, ?_⟩, fun _ _ _ => w231073 h3 e, fun q h z => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨M, rfl⟩)
    · exact ⟨w676386 w290344, fun a m => ⟨(w606218 h3 m).1, (w690378 h3 m).2, fun _ => w893178 m⟩⟩
    · simp only [gi q]
      exact ⟨⟨w676386 w290344, one_mem _⟩, fun a m => ⟨(w606218 h3 m.1).1, ⟨(w690378 h3 m.1).2, w378865 m.2 (by
        rw [w994853 h3 m.1]; exact one_mem _)⟩, fun _ m' => ⟨w893178 m.1 m'.1, mul_mem m.2 m'.2⟩⟩⟩
    · exact ⟨w932978, fun a m => ⟨(w606218 h3 m.1).1, w520097 h3 m, fun _ => w459576 m⟩⟩
  · have u := (w606218 h3 m).1
    obtain ⟨d, α, k, a1, rfl, w456038⟩ := m
    refine ⟨d, a1.1, u, (w039603 a1.1).2 fun q => ?_, (w039603 a1.1).2 fun q => ?_⟩
    · simpa only [mul_one] using (w228848 a1).mul (w866055 w456038) (by positivity) one_pos.le
    · rw [Matrix.mul_inv_rev, w803080 a1]
      simpa only [one_mul] using (w396064.1 (w558873 h3 w456038).2.2 q).mul (w228848 (w991288 a1)) one_pos.le (by positivity)
  · obtain ⟨d, α, a1, a2, a3⟩ := w086941 h3 (w840255 p e eg (by omega)) m
    exact ⟨d, _, a1, w991288 a2, by rwa [inv_eq_left_inv (w735497 a2)]⟩
  · obtain ⟨u, u1, w780697⟩ := hc _ h ((q.1.1 : ℚ_[q.1.1]) ^ (c' + 3)) (pow_ne_zero _ (Nat.cast_ne_zero.2 q.1.2.ne_zero)) z
    obtain ⟨τ, t1, rfl, t2⟩ := w329327 h3 w110666 w597550 u1
    exact ⟨τ, (gi q τ).2 ⟨t1, w676020 (algebraMap _ _) u1⟩, t2, fun x i k => by
      rw [w780697 x i k, ← _root_.zpow_natCast, ← _root_.zpow_mul, Nat.cast_mul, mul_assoc]⟩

end w581521.w380013.B

import P.M10936
import P.M43356
import P.M76931
import P.M94854

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.Q
open Matrix Complex w581521.w380013 w581521.w380013.w559729 w581521.w380013.K w581521.L Filter Topology
open w933418 (w940399 v159054 v083616)
variable {D : w063846} {s : w681938} {E E' : w196953 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : w427199 s.s.N ℂ} {x y : w295602 D.n ℝ}
  {Z : w295602 s.s.N ℂ} {Λ : w476069.v574918 s.l}

theorem w623490 (Z : w295602 s.s.N ℂ) : ex s.H Z = w651116 (ad s.H.L ℂ Z) := by rw [ex, Ring.inverse_eq_inv', w651116]
theorem w233688 (h : ad s.H.L ℂ Z ^ 3 = 0) : w954675 s.H.L (ex s.H Z) ∧ ex s.H Z * ex s.H (-Z) = 1 := by
  rw [w623490, w623490, w846479]; exact ⟨w226215 h, w083234 h⟩
theorem w671267 (h : w135607 s.H s.μ Λ Z) : ad s.H.L ℂ Z ^ 3 = 0 := (pow_three _).trans ((w113447 s).w881442 h h h)
theorem w777485 (h : ad s.H.L ℂ Z ^ 3 = 0) (z : ℂ) : ad s.H.L ℂ (z • Z) ^ 3 = 0 := by rw [w758509, smul_pow, h, smul_zero]
theorem w952639 (h : w135607 s.H s.μ Λ Z) (z : ℂ) : w135607 s.H s.μ Λ (z • Z) := fun i e => h i (right_ne_zero_of_mul e)
theorem w253798 (h : w135607 s.H s.μ Λ Z) : w135607 s.H s.μ ⊤ Z := fun i e => ⟨(h i e).1, trivial⟩
theorem w720762 : ex s.H (0 : w295602 s.s.N ℂ) = 1 := by simp [ex, w611040]
theorem w568379 : v071449 s (ex s.H (-Z) * E) 0 x ↔ v071449 s E Z x := by rw [v071449, neg_zero, w720762, Matrix.one_mul, v071449]
theorem w106151 : v071449 s E 0 y ↔ y ∈ D.X ∧ (∃ S, w380327 E S) ∧ w938593 s.H.L (v130047 s) (v130047 s - E *ᵥ v337716 y) := by
  rw [v071449, neg_zero, w720762, Matrix.one_mul]; exact and_congr_right w670917
theorem w259947 (a : v071449 s E Z x) (b : v071449 s E Z y) : x = y := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := w106151.1 (w568379.2 a)
  obtain ⟨k, -, v⟩ := w106151.1 (w568379.2 b)
  have := congrArg (S *ᵥ ·) ((v.w118672 w854941.1 (h.w246440 k) _).1 (v.v121055 u))
  simp only [← (h.w566160 _ _).1, sub_sub_sub_cancel_left] at this
  rw [mulVec_sub S, h.w302158 m, h.w302158 k, show v337716 x - v337716 y = v337716 (x - y) from funext fun _ => (ofReal_sub _ _).symm] at this
  exact sub_eq_zero.1 (w710857 (w938593.wt (w906345 (connectedComponentIn_subset _ _ k)) this))
theorem w020202 (p : v071449 s E 0 y) (a : Lie.v298013 s.H.L q) (f : w925180 s.H s.μ q) : v071449 s (q * E) 0 y := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := w106151.1 p
  obtain ⟨q', e⟩ := a.1.exists_right_inv
  have k := (w680675 a.2 e).1 f
  refine w106151.2 ⟨m, ⟨_, h.v905798 a.2 e⟩, ?_⟩
  simpa only [mulVec_sub, sub_add_sub_cancel, mulVec_mulVec] using
    k.add ((k.w118672 w854941.1 (w954675.w246440 a.2 e w854941.1) _).2 (w954675.up a.2 e u))
theorem w443893 (p : v071449 s E 0 y) (p' : v071449 s E' 0 y) : ∃ q, Lie.v298013 s.H.L q ∧ w925180 s.H s.μ q ∧ E' = q * E := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := w106151.1 p
  obtain ⟨-, ⟨S', h'⟩, u'⟩ := w106151.1 p'
  have k : ∀ v, E' *ᵥ S *ᵥ E *ᵥ v = E' *ᵥ v := fun v => by
    rw [← sub_eq_zero, ← mulVec_sub, h'.ker, ← h.ker, mulVec_sub, h.w410163, sub_self]
  have e : E' * S * (E * S') = 1 := ext_iff_mulVec.2 fun z => by simp only [← mulVec_mulVec, k, h'.w410163, one_mulVec]
  have a : w954675 s.H.L (E' * S) := fun z => ext_iff_mulVec.2 fun v => by simp only [← mulVec_mulVec, ← h'.w986238, h.as, h.w410163]
  have w := a.up e u
  rw [mulVec_sub, ← mulVec_mulVec (E *ᵥ _), k] at w
  exact ⟨_, ⟨IsUnit.of_mul_eq_one _ e, a⟩, (w680675 a e).2 (by
    simpa only [sub_sub_sub_cancel_right] using u'.v121055 ((u'.w118672 w854941.1 (h'.w246440 m) _).2
      ((w.w118672 (a.w246440 e w854941.1) (h'.w246440 m) _).1 w))), ext_iff_mulVec.2 fun v =>
        (k v).symm.trans ((mulVec_mulVec _ _ _).trans (mulVec_mulVec _ _ _))⟩
theorem w320326 {d α} (h : w940399 D D d α) : w954675 D.L (v083616 α) ∧ ∀ y, v337716 (v159054 α y) = v083616 α *ᵥ v337716 y := by
  rw [← show (w343542 α).map ofReal = v083616 α from Matrix.ext fun i j => ofReal_ratCast _]
  exact ⟨(w234091.Ab.w556210 ⟨isUnit_det_of_right_inverse (B := w343542 α⁻¹) (by rw [← w932100, w518282 h, w261683]), w381899 h.2.1⟩).2,
    w801708 _⟩
theorem w930579 {d α} (p : v071449 s E 0 y) (k : w940399 D D d α) (e : E' * v083616 α = E) : v071449 s E' 0 (v159054 α y) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := w106151.1 p
  obtain ⟨a, b⟩ := w320326 k
  have i : v083616 α * v083616 α⁻¹ = 1 := by rw [← K.w728465, w518282 k, K.w501138]
  have o : Function.Surjective (v083616 α).mulVec := fun v => ⟨v083616 α⁻¹ *ᵥ v, by rw [mulVec_mulVec, i, one_mulVec]⟩
  have g : ∀ v, E' *ᵥ v083616 α *ᵥ v = E *ᵥ v := fun v => by rw [mulVec_mulVec, e]
  refine w106151.2 ⟨k.2.1.2 y m, ⟨v083616 α * S, fun z => by rw [← mulVec_mulVec, g, h.w410163], o.forall₂.2 fun c v => by
    rw [← a.w059037, g, g, g, h.w986238], o.forall.2 fun c z => by rw [← mulVec_mulVec, ← mulVec_mulVec, ← a.w059037, g, h.as],
    o.forall.2 fun v => ?_⟩, by rwa [b, g]⟩
  have t : ∀ x, D.w046811 (v159054 α x) *ᵥ v083616 α *ᵥ v = 0 ↔ D.w046811 x *ᵥ v = 0 := fun x => by
    rw [w063846.w046811, b, ← a.w059037]
    exact map_eq_zero_iff (v083616 α).mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ i))
  rw [g, h.ker]
  exact ⟨fun c x n => by
    rw [← w221738 x, ← w518282 k, w354353, t]; exact c _ ((w991288 k).2.1.2 x n), fun c x n => (t x).1 (c _ (k.2.1.2 x n))⟩

theorem w387437 (w059429 : N.w943397) (w589918 : v783488.w832119) : w314186 := fun D s E y p => by
  refine ⟨fun x a => w259947 a p, fun q => w020202 p, fun E' => w443893 p, fun d α E' => w930579 p, fun Z h3 => ?_⟩
  obtain ⟨m, ⟨S, h⟩, u⟩ := w106151.1 p
  obtain ⟨Φ, f1, -, f2⟩ := w059429 D _ (mem_connectedComponentIn D.mem) y m
  have w464246 : AnalyticAt ℂ (fun (z : ℂ) i j => lift E S (ex s.H (z • Z)) i j) 0 := analyticAt_pi_iff.2 fun i =>
    analyticAt_pi_iff.2 fun j => by
      simp only [lift, ex, w758509, smul_pow, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
  have w586492 : lift E S (ex s.H ((0 : ℂ) • Z)) = 1 := by rw [zero_smul, w720762, v653947]
  have ev : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ x, v071449 s E (z • Z) x ∧ D.co D.y₀ x = Φ (lift E S (ex s.H (z • Z))) :=
    (w464246.continuousAt.tendsto.eventually ((congrArg 𝓝 w586492).le (f2 _ univ_mem))).mono fun z k => by
      obtain ⟨a, e⟩ := w233688 (w777485 h3 z)
      obtain ⟨x, -, b, c⟩ := k ⟨isUnit_det_of_right_inverse (h.v438869.trans (by rw [e, v653947])), h.w550650 a⟩
      exact ⟨x, (h.w601178 u m a e).2 b, c⟩
  refine ⟨ev.choice.imp fun w k => ⟨h3, k.mono fun z => And.left⟩, fun w k => ?_⟩
  have a : AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0 := (f1.comp_of_eq w464246 w586492).congr ((ev.and k.2).mono
    fun z ⟨⟨x, b, c⟩, d⟩ => (w259947 b d ▸ c :).symm)
  obtain ⟨c, -⟩ := w589918 D
  obtain ⟨l, hl⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have e : ∀ x ∈ D.X, l (D.co D.y₀ x) = c.cd x := fun x n =>
    (congrArg l (c.bij.2 x n).2.2.symm).trans (LinearMap.congr_fun hl _)
  obtain rfl : w 0 = y := w259947 (zero_smul ℂ Z ▸ k.2.self_of_nhds) p
  have b : AnalyticAt ℝ w 0 := ((c.w464246.1 _ (c.bij.2 _ m).1).comp_of_eq
    (((LinearMap.toContinuousLinearMap l).analyticAt _).comp a).restrictScalars (e _ m)).congr
      (k.2.mono fun z n => (congrArg c.pt (e _ n.1)).trans (c.bij.2 _ n.1).2.1)
  exact ⟨a, by simpa only [sub_zero] using b.differentiableAt.isBigO_sub⟩

def v288669 {N : ℕ} {ι : Type} (F : w295602 N ℂ → ι → ℂ) : Prop := ∀ i, (F · i) ∈ (MvPolynomial.aeval (R := ℂ) fun j (Z : w295602 N ℂ) => Z j).range
section
variable {N : ℕ} {ι κ : Type} {F G : w295602 N ℂ → ι → ℂ}
theorem v288669.ev (h : v288669 F) (i : ι) : ∃ P, ∀ Z, MvPolynomial.eval Z P = F Z i := (h i).imp fun P e Z =>
  (MvPolynomial.comp_aeval_apply (fun j (Z : w295602 N ℂ) => Z j) (Pi.evalAlgHom ℂ _ Z) P).symm.trans (congrFun e Z)
theorem v288669.const (v : ι → ℂ) : v288669 fun _ : w295602 N ℂ => v := fun i => Subalgebra.algebraMap_mem _ (v i)
theorem v288669.v011996 : v288669 fun Z : w295602 N ℂ => Z := fun i => ⟨.X i, MvPolynomial.aeval_X _ i⟩
theorem v288669.add (h : v288669 F) (k : v288669 G) : v288669 fun Z => F Z + G Z := fun i => add_mem (h i) (k i)
theorem v288669.v121055 (h : v288669 F) (k : v288669 G) : v288669 fun Z => F Z - G Z := fun i => sub_mem (h i) (k i)
theorem v288669.smul (h : v288669 F) (c : ℂ) : v288669 fun Z => c • F Z := fun i => Subalgebra.smul_mem _ (h i) c
theorem v288669.v481252 [Fintype ι] {M : w295602 N ℂ → Matrix κ ι ℂ} (k : ∀ a, v288669 (M · a)) (h : v288669 F) : v288669 fun Z => M Z *ᵥ F Z := fun a =>
  (congrArg (· ∈ _) (funext fun Z => Finset.sum_apply Z _ _)).mp (sum_mem fun i _ => mul_mem (k a i) (h i))
theorem v288669.v957874 [Fintype ι] (h : v288669 F) (M : Matrix κ ι ℂ) : v288669 fun Z => M *ᵥ F Z := .v481252 (fun a => .const (M a)) h
theorem v288669.ex {F G : w295602 N ℂ → w295602 s.s.N ℂ} (h : v288669 F) (k : v288669 G) : v288669 fun Z => ex s.H (F Z) *ᵥ G Z := by
  have a : ∀ a, v288669 fun Z => ad s.H.L ℂ (F Z) a := fun a b => (congrArg (· ∈ _) (funext fun Z => (dotProduct_comm _ _).trans
    (w158843 (F Z) a b).symm)).mp (h.v957874 (of fun (_ : Unit) c => (s.H.L.c c a b : ℂ)) ())
  simpa only [w380013.ex, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec] using
    (k.add (.v481252 a k)).add ((v288669.v481252 a (.v481252 a k)).smul _)
theorem v288669.lift {F : w295602 N ℂ → w295602 s.s.N ℂ} {G : w295602 N ℂ → w295602 D.n ℂ} (h : v288669 F) (k : v288669 G) :
    v288669 fun Z => lift E S (w380013.ex s.H (F Z)) *ᵥ G Z := by
  simpa only [w332363] using ((h.ex (k.v957874 E)).v957874 S).add (k.v121055 ((k.v957874 E).v957874 S))
end
theorem proj {V : w508236 D.n} (o : D.w496948 V y) : ∃ π : w427199 D.n ℝ, (∀ w, π *ᵥ w = 0 ↔ w ∈ w398963 V) ∧
    ∀ t, (∀ z ∈ w398963 V, ad D.L ℝ t *ᵥ z ∈ w398963 V) → Commute (π.map ofReal) (ad D.L ℂ (v337716 t)) := by
  obtain ⟨N, v, p⟩ := w689488 o
  have P : H.w243065.w071842 D (w398963 V) N _ := ⟨w234091.w006108.v527400 p, fun a _ m => w234091.w006108.v638756 p a m, w585499 o⟩
  refine ⟨(N : ℝ) • 1 - _, fun w => ?_, fun t k => (congrArg (Commute _) (w108612 t)).mpr
    ((((Commute.one_left _).smul_left _).sub_left (P.v888293 k)).map ofRealHom.mapMatrix)⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  exact ⟨fun e => ((w398963 V).smul_mem_iff (w234091.w006108.v918797 p).ne').1 (e ▸ P.mem w), fun m => (P.v062926 m).symm⟩

theorem w224524 (p : v071449 s E 0 y) : ∃ g : w295602 s.s.N ℂ → w427199 D.n ℂ, (∀ (c : ℂ) F, v288669 F → v288669 fun Z => g (c • Z) *ᵥ F Z) ∧
    ∀ Z x, w135607 s.H s.μ ⊤ Z → v071449 s E Z x → (∀ v, g Z *ᵥ g (-Z) *ᵥ v = v ∧ g (-Z) *ᵥ g Z *ᵥ v = v ∧
      (w938593 D.L (v337716 x) v ↔ w938593 D.L (v337716 y) (g (-Z) *ᵥ v))) ∧ w938593 D.L (v337716 x) (v337716 x - g Z *ᵥ v337716 y) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := w106151.1 p
  refine ⟨fun Z => lift E S (ex s.H Z), fun c F => (v288669.v011996.smul c).lift, fun Z x l k => ?_⟩
  obtain ⟨a, e⟩ := w233688 (w671267 l)
  have b := ((h.w601178 u m a e).1 k).2
  rw [w957593] at b
  have e1 := h.v438869.trans ((congrArg _ e).trans v653947)
  have e2 := mul_eq_one_comm.1 e1
  have g := h.w550650 a
  refine ⟨fun v => ⟨by rw [mulVec_mulVec, e1, one_mulVec], by rw [mulVec_mulVec, e2, one_mulVec], (w938593.w118672
    (w906345 (connectedComponentIn_subset _ _ k.1)) (g.w246440 e1 (w906345 (connectedComponentIn_subset _ _ m))) b v).trans
      ⟨fun c => ?_, fun c => ?_⟩⟩, b⟩
  · have := (g.v308409 e1).up e2 c
    rwa [mulVec_mulVec (v337716 y), e2, one_mulVec] at this
  · have := g.up e1 c
    rwa [mulVec_mulVec v, e1, one_mulVec] at this
theorem w425222 : w031924 := fun D s E y p V y₁ o => by
  obtain ⟨π, p1, p2⟩ := proj o
  obtain ⟨g, w613781, t⟩ := w224524 p
  have w042049 := w613781 1
  have w182631 := w613781 (-1)
  simp only [neg_smul, one_smul] at w042049 w182631
  have cs : ∀ x, v337716 (π *ᵥ (x - y₁)) = π.map ofReal *ᵥ (v337716 x - v337716 y₁) := fun x =>
    (w801708 _ _).trans (congrArg _ (funext fun _ => ofReal_sub _ _))
  have w374330 : ∀ x ∈ D.v460018 V y₁, ∀ v, w938593 D.L (v337716 x) v → w938593 D.L (v337716 x) (π.map ofReal *ᵥ v) := fun x n v c => by
    have := (p2 x (w922871 (w021238 o n).2.2)).smul_right I
    rw [w938593, mulVec_mulVec, w804872, v926915, ← (((this.mul_right this).sub_right this).smul_right _).eq, ← mulVec_mulVec]
    exact congrArg _ c
  generalize π.map ofReal = ϖ at cs w374330
  refine ⟨{P | ∀ Z x, w135607 s.H s.μ ⊤ Z → v071449 s E Z x → x ∈ D.v460018 V y₁ → MvPolynomial.eval Z P = 0}, fun Z x l k =>
    ⟨fun n P a => a Z x l k n, fun a => ⟨k.1, (p1 _).1 (w710857 (w938593.wt (w906345 (connectedComponentIn_subset _ _ k.1)) ?_))⟩⟩⟩
  have us : ∀ F, v288669 F → (∀ Z x, w135607 s.H s.μ ⊤ Z → v071449 s E Z x → x ∈ D.v460018 V y₁ → w938593 D.L (v337716 x) (F Z)) → w938593 D.L (v337716 x) (F Z) :=
    fun F f b => ((t Z x l k).1 _).2.2.2 (sub_eq_zero.1 (funext fun i => by
      obtain ⟨P, e⟩ := (((w182631 F f).v957874 (w804872 (v926915 D.L (v337716 y)))).v121055 (w182631 F f)).ev i
      exact (e Z).symm.trans (a P fun Z x l k n => (e Z).trans (congrFun (sub_eq_zero.2
        (((t Z x l k).1 _).2.2.1 (b Z x l k n))) i))))
  have u1 := us _ (((w042049 _ (.const (v337716 y))).v121055 (.const (v337716 y₁))).v957874 ϖ) fun Z x l k n => by
    have := w938593.v121055 (v := v337716 (π *ᵥ (x - y₁))) (by rw [(p1 _).2 n.2]; exact mulVec_zero _) (w374330 x n _ (t Z x l k).2)
    rwa [cs, ← mulVec_sub, sub_sub_sub_cancel_left] at this
  have w780697 := us _ ((w042049 _ (.const (g (-Z) *ᵥ (v337716 x - g Z *ᵥ v337716 y)))).v957874 ϖ) fun Z' x' l' k' n => w374330 x' n _
    (((t Z' x' l' k').1 _).2.2.2 (by rw [((t Z' x' l' k').1 _).2.1]; exact ((t Z x l k).1 _).2.2.1 (t Z x l k).2))
  have w991243 := w780697.add u1
  rwa [((t Z x l k).1 _).1, ← mulVec_add, sub_add_sub_cancel, ← cs] at w991243

theorem w181818 (ln : w314186) (w599009 : F.w997614) : w972990 := fun D s E y p Λ M U y₀ o g => by
  classical
  have k := fun γ : D.w499190 M => w599009 D D _ U y₀ (w285445 (w316940 γ.2)) o
  simp only [show ∀ γ : w473129 D.n, (w343542 (w430843 γ)).mulVec = v089970 γ from fun γ => funext (w149260 γ)] at k
  choose T hT using fun γ : D.w499190 M => w425222 D s E y p _ _ (k γ).1
  obtain ⟨A, a1, a2⟩ : ∃ A : w295602 s.s.N ℂ →ₗ[ℂ] w295602 s.s.N ℂ, (∀ v, w135607 s.H s.μ Λ (A v)) ∧ ∀ v, w135607 s.H s.μ Λ v → A v = v :=
    ⟨(diagonal fun i => if s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ then 1 else 0).mulVecLin, fun v i e => by_contra fun n =>
      e ((mulVec_diagonal _ _ i).trans (by rw [if_neg n, zero_mul])), fun v l => funext fun i =>
        (mulVec_diagonal _ _ i).trans (by
          split_ifs with n
          exacts [one_mul _, (zero_mul _).trans (by_contra fun e => n (l i (Ne.symm e)))])⟩
  have : Countable (w427199 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (w473129 D.n) := Units.val_injective.countable
  have w464246 := fun (c : ℂ) => AnalyticOnNhd.eval_linearMap (c • A)
  obtain ⟨⟨γ, n⟩, v, w573381⟩ := nonempty_interior_of_iUnion_of_closed (f := fun a : D.w499190 M × ℕ => ⋂ P ∈ T a.1,
    {v | MvPolynomial.eval (((1 / ((a.2 : ℂ) + 1)) • A) v) P = 0}) (fun a => isClosed_biInter fun P _ =>
      isClosed_eq (w464246 _ P).continuous continuous_const) (Set.eq_univ_of_forall fun v => by
      obtain ⟨w, l⟩ := ((ln D s E y p).2.2.2.2 _ (w671267 (a1 v))).1
      obtain ⟨n, b, γ, c, x, d, e⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (l.2.and (g _ w (a1 v) l))).exists
      exact Set.mem_iUnion.2 ⟨(⟨γ, c⟩, n), Set.mem_iInter₂.2 ((hT ⟨γ, c⟩ _ _ (w253798 (w952639 (a1 v) _)) b).1
        ((k ⟨γ, c⟩).2.1.le ⟨x, d, e.symm⟩))⟩)
  refine ⟨γ, γ.2, fun x ⟨Z, l, b⟩ => (k γ).2.1.ge ((hT γ Z x (w253798 l) b).2 fun P a => ?_)⟩
  have := congrFun ((w464246 _ P).eq_of_eventuallyEq analyticOnNhd_const (Eventually.mono (mem_interior_iff_mem_nhds.1 w573381)
    fun v c => Set.mem_iInter₂.1 c P a)) (((n : ℂ) + 1) • Z)
  rwa [LinearMap.smul_apply, map_smul, a2 Z l, one_div, inv_smul_smul₀ n.cast_add_one_ne_zero] at this

theorem v382616 (a : w231902 s.H Λ q) (u : IsUnit (v879687 s.H s.μ q)) (p : v071449 s (q * E) 0 x) : x ∈ w559729 s Λ E := by
  obtain ⟨Z, ⟨l, f⟩, -⟩ := (w113447 s).w641148 a u
  have b := w939312 a ((w113447 s).w107602 l)
  have := w020202 p (w860305 b).1 (v165967 f (w433939 b))
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (w433939 a), inv_eq_right_inv (w233688 (w671267 l)).2]
    at this
  exact ⟨Z, l, w568379.1 this⟩
theorem w020213 {A : Type} [TopologicalSpace A] {a : A} {g : A → w427199 s.s.N ℂ} {B : Set A} (c : ContinuousWithinAt g B a)
    (u : IsUnit (v879687 s.H s.μ (g a))) : ∀ᶠ z in 𝓝[B] a, IsUnit (v879687 s.H s.μ (g z)) :=
  (((show Continuous fun g : w427199 s.s.N ℂ => (v879687 s.H s.μ g).det by unfold v879687; fun_prop).continuousAt.comp_continuousWithinAt
    c).eventually_ne ((isUnit_iff_isUnit_det _).1 u).ne_zero).mono fun _ h => (isUnit_iff_isUnit_det _).2 h.isUnit
theorem w515073 : Continuous fun Z : w295602 s.s.N ℂ => ex s.H Z := by
  have : Continuous (ad s.H.L ℂ) := (w447472 s.H.L ℂ).continuous_of_finiteDimensional
  unfold ex; fun_prop
theorem w778086 (a : w231902 s.H Λ q) (f : w925180 s.H s.μ q) : w141995 s Λ (q * E) (w559729 s Λ E) := fun Z w l k =>
  (k.2.and (nhdsWithin_univ (0 : ℂ) ▸ w020213 (g := fun z : ℂ => ex s.H (-(z • Z)) * q)
    ((w515073.comp (by fun_prop)).mul continuous_const).continuousWithinAt (by
      simpa only [zero_smul, neg_zero, w720762, one_mul] using (w113447 s).w814055 a f))).mono fun z b =>
    v382616 (w939312 ((w113447 s).w107602 (neg_smul z Z ▸ w952639 l (-z))) a) b.2 (by rw [Matrix.mul_assoc]; exact w568379.2 b.1)
theorem w550488 {A : Subring ℂ} (h : q ∈ w476069.G s.H Λ A) : w231902 s.H Λ q := by
  have one : w231902 s.H Λ (1 : w427199 s.s.N ℂ) := w835229
  let M : Submonoid (w427199 s.s.N ℂ) := ⟨⟨{g | w467740 s.H Λ g}, fun a b => w467740.mul a b fun _ s _ t => Λ.add_mem s t⟩, one.2⟩
  refine ⟨(w951185 s.hH.1 ℂ).w667625 h, (sup_le (w476069.w935568 fun _ _ _ _ => w752984 Λ.zero_mem _) (w476069.w185369 fun i _ b _ _ => ?_) : _ ≤ M) h⟩
  have k : w467740 s.H Λ (ad s.H.L ℂ (Pi.single i 1)) := w734571.ad fun j e => by
    obtain rfl : j = i := by_contra fun c => e (Pi.single_eq_of_ne c _)
    exact b
  exact (w467740.add one.2 (k.smul _)).add (w467740.smul (M.pow_mem k 2) _)
theorem w160455 : w472668 := fun _ _ _ _ _ _ _ h => w778086 (w550488 h)

end w581521.w438664.Q

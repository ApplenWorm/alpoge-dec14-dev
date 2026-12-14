import P.M98960
import P.M60517
import P.M51856
import P.M26085

set_option autoImplicit false
noncomputable section
namespace w581521.v132643.B
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 MvPolynomial w581521.w701186
open w581521.w934757 (w086941 w176056 w644741)
open w933418 (w940399 v159054 w277309 v083616)
open w964983.P (w902096)
variable {T : w534253} {D D' : w063846} {o : w057085 T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.v410370} {m : T.w558391} {x x' : T.X} {g : T.G}
  {γ : w473129 D'.n} {d M N a : ℕ} {A : Subgroup T.G} {κ : Type}

def w772616 (ξ : (Fin (a + 1) → κ) → ℂ) (θ : κ → ℂ) : Prop := ∃ s ≠ 0, ∀ I, ξ I = s * ∏ l, θ (I l)
theorem w772616.v164908 {ξ : (Fin (a + 1) → κ) → ℂ} {θ} (h : w772616 ξ θ) (i) : ξ (fun _ => i) ≠ 0 ↔ θ i ≠ 0 := by
  obtain ⟨s, n, e⟩ := h; simp [e, n]
theorem w772616.eq {ξ : (Fin (a + 1) → κ) → ℂ} {θ} (h : w772616 ξ θ) {i} (n : θ i ≠ 0) (I) : ξ I = ξ (fun _ => i) * ∏ l, θ (I l) / θ i := by
  obtain ⟨s, -, e⟩ := h
  rw [e, e, mul_assoc, ← Finset.prod_mul_distrib]; simp only [mul_div_cancel₀ _ n]
theorem w227920 {e : m.κ ≃ (Fin (a + 1) → κ)} {θ : κ → ℂ} (h : ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, θ (e i j)) :
    w772616 (fun I => T.ev x (m.z (e.symm I))) θ :=
  h.imp fun _ q => ⟨fun z => let ⟨i, n⟩ := m.w096560 x; n (by rw [q, z, zero_mul]), fun I => (q _).trans (by rw [e.apply_symm_apply])⟩
theorem w719578 (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem w698027 (h : α * o.mat g = w277309 γ.1 * α) (x : T.X) : v749107 o α (g • x) = v089970 γ (v749107 o α x) := (w485636 h x).trans (w149260 _ _)
theorem w109936 (w924829 : F.w311857) {ι : Type} (s : Finset ι) (f : ι → w295602 D.n ℝ → ℂ) (h : ∀ i, f i ∈ w902096 D) (z : ∀ y ∈ D.X, ∏ i ∈ s, f i y = 0) :
    ∃ i, ∀ y ∈ D.X, f i y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using z _ w964983.P.w350410
  | insert i s n ih =>
    exact ((w234091.w330145.w075266 D.y₀ ▸ (w924829 D ⊤ _ (w234091.w330145.w013440 w964983.P.w350410)).2.2.2.2.2.2.2.1) _ _ (h i).1 (prod_mem fun i (_ : i ∈ s) => h i).1
      fun y k => by rw [← z y k, Finset.prod_insert n, Finset.prod_apply]).elim (⟨i, ·⟩) fun q => ih fun y k => by rw [← q y k, Finset.prod_apply]
theorem w699834 (w059456 : F.w406020) (hx : v568754.w444342) {f} (h : f ∈ w902096 D) (z : ∀ y, D.w296332 y → f y = 0) : ∀ y ∈ D.X, f y = 0 := fun y k =>
  isClosed_singleton.closure_subset_iff.2 (Set.forall_mem_image.2 fun _ q => z _ q.2) (((((hx D).2.1 f h.1).1 y k).mono fun _ q =>
    q.2.1).mem_closure_image ((w059456 D).2.2 ⊤ y ⟨k, fun _ _ _ _ => trivial, L.w889875⟩))
variable (h : w940399 D D' d α)
include h
theorem w296547 (x : T.X) : v749107 o α x ∈ D'.X := h.2.1.2 _ (w719578 x)
theorem w814263 (o : w057085 T D) {y} (k : y ∈ D'.X) : ∃ x, v749107 o α x = y := by
  obtain ⟨β, hb, -, b⟩ := w790773 h
  exact (o.im.1.ge (hb.2.1.2 y k)).imp fun x q => (congrArg (v159054 α) q).trans ((w354353 α β y).symm.trans (by rw [b, w221738]))
theorem w919231 (q : v749107 o α x = v749107 o α x') : ∃ s : ℂˣ, x' = s • x := by
  obtain ⟨β, -, b, -⟩ := w790773 h
  exact (o.im.2 _ _).1 (by simpa only [v749107, ← w354353, b, w221738] using congrArg (v159054 β) q)
theorem lift (o : w057085 T D) (k : γ ∈ D'.w499190 M) : ∃ g, α * o.mat g = w277309 γ.1 * α := by
  obtain ⟨β, hb, -, b⟩ := w790773 h
  exact ((o.inj.2 _).2 (w138600 (w138600 h (w508714 k).choose_spec).choose_spec hb)).imp fun g q => by
    rw [q, ← Matrix.mul_assoc, b, Matrix.one_mul]
theorem w080466 {γ' : w473129 D'.n} (e : w277309 γ.1 * α = w277309 γ'.1 * α) : γ = γ' := by
  obtain ⟨β, -, -, b⟩ := w790773 h
  exact Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by simpa only [Matrix.mul_assoc, b, Matrix.mul_one] using congrArg (· * β) e))
theorem w098829 (p : 0 < N) (l : w816164 o α N A) : A ∈ T.Op :=
  let ⟨M, a, _, b⟩ := (w234091.v747052.v473848 D D' α (w285445 h)).2 N p
  (o.op A).2 ⟨M, a, fun g γ k q => (l g).2 ((b γ k).imp fun _ s => ⟨s.1, q ▸ s.2.symm⟩)⟩
theorem w798962 (p : 0 < M) (t : 3 ∣ M) (is : Is o α C M m) {y} (k : y ∈ D'.X) (r : ∀ i j, C.θ M y i / C.θ M y j ∈ w340002) :
    ∃ x, v749107 o α x = y ∧ m.v542217 w340002 x := by
  obtain ⟨x, rfl⟩ := w814263 h o k
  obtain ⟨a, e, v, -⟩ := is.w644741
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C.base M p t).1.model.ne _ k)
  have n' := ((w227920 (v x)).v164908 j).2 n
  refine ⟨(Units.mk0 _ n')⁻¹ • x, w199244 _ _, e.symm.surjective.forall.2 fun I => ?_⟩
  rw [w395293, (w227920 (v x)).eq n I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ n']
  exact prod_mem fun k _ => r _ _
theorem w636148 (w632206 : w868753) (m : T.w558391) (p : 0 < M) (l : w816164 o α M A) : ∃ μ : T.X → ℂ, (∀ x, μ x ≠ 0) ∧ ∀ n,
    (∀ f ∈ T.v062926 A, T.v593690 n f → ∃ G, D'.w387038 M (T.k * n) G ∧ ∀ x, T.ev x f = μ x ^ n * G (v749107 o α x)) ∧ ∀ G, D'.w387038 M (T.k * n) G →
      ∀ Λ : ℂ →ₗ[w340002] w340002, ∃ f ∈ T.v062926 A, T.v593690 n f ∧ ∀ x, m.v542217 w340002 x → T.ev x f = Λ (μ x ^ n * G (v749107 o α x)) := by
  obtain ⟨β, hb, w747348, -⟩ := w790773 h
  obtain ⟨j, w630743, w367541, w030712, -, w437510, w908106, -⟩ := w632206 D D' d α h
  obtain ⟨-, -, -, -, -, w851291, -⟩ := w632206 D' D d β hb
  obtain ⟨N, p', q⟩ := (o.op A).1 (w098829 h p l)
  choose τ e using fun x => (o.im.2 _ x).1 (o.sc _ (w719578 x)).1
  have ev : ∀ {n f}, T.v593690 n f → ∀ x, T.ev x f = (τ x).1 ^ n * T.ev (o.sec (o.pr x)) f := fun k x => (congrArg (T.ev · _) (e x)).trans (k _ _)
  have zc : ∀ {n} (γ : w473129 n), v083616 (w277309 γ.1) = γ.1.map Int.cast := fun γ => Matrix.ext fun _ _ => Rat.cast_intCast _
  replace w908106 := fun g γ (k : γ ∈ D'.w499190 M) => w908106 (o.mat g) (w277309 γ.1) (w285445 ((o.inj.2 _).1 ⟨g, rfl⟩).choose_spec) (w285445 (w508714 k).choose_spec)
  have mu : ∀ g, ∀ γ ∈ D'.w499190 M, α * o.mat g = w277309 γ.1 * α → ∀ x, τ x / j (o.pr x) ^ T.k =
      τ (g • x) / j (o.pr (g • x)) ^ T.k * D'.w825404 (γ.1.map Int.cast) (v749107 o α x) ^ T.k := fun g γ k r x => by
    obtain ⟨s, s1, s2⟩ := (o.sc _ (w719578 x)).2 g
    have : (τ x)⁻¹ * (τ (g • x) * s) = 1 := w091934 (m := m) (x := g • o.sec (o.pr x)) fun i => by
      rw [mul_smul, mul_smul, ← s1, ← o.eqv, ← e, ← T.w067924, ← eq_inv_smul_iff.2 (e x).symm]
    rw [inv_mul_eq_one.1 this, Units.val_mul, s2, ← zc, v749107, eq_div_of_mul_eq (w030712 _ (w719578 x)) (w908106 g γ k r _ (w719578 x)), ← o.eqv]
    have := w030712 _ (w719578 (o := o) (g • x))
    rw [div_pow, mul_pow]; field_simp
  have n0 : ∀ x, τ x / j (o.pr x) ^ T.k ≠ 0 := fun x => div_ne_zero (τ x).ne_zero (pow_ne_zero _ (w030712 _ (w719578 x)))
  refine ⟨_, n0, fun n => ⟨fun f k dg => ?_, fun G k Λ => ?_⟩⟩
  · have e : ∀ x, T.ev x f = (τ x / j (o.pr x) ^ T.k) ^ n * (T.ev (o.sec (v159054 β (v749107 o α x))) f * j (v159054 β (v749107 o α x)) ^ (T.k * n)) := fun x => by
      have := w030712 _ (w719578 (o := o) x)
      rw [v749107, ← w354353, w747348, w221738, ev dg x, div_pow, pow_mul]; field_simp
    refine ⟨_, ⟨w851291 _ ((w902096 D).mul_mem ((o.w357546 N n (fun y => T.ev (o.sec y) f) p').2 ⟨1, fun _ => 1, fun _ => f, fun _ =>
      ⟨dg, fun a γ s t => k a (q a γ s t)⟩, by simp⟩).1 ((w902096 D).pow_mem w630743 (T.k * n))), fun γ s y t => ?_⟩, e⟩
    obtain ⟨x, rfl⟩ := w814263 h o t
    obtain ⟨g, r⟩ := lift h o s
    refine mul_left_cancel₀ (pow_ne_zero n (n0 (g • x))) ?_
    rw [← w698027 r, ← mul_assoc _ (_ ^ _), pow_mul (D'.w825404 _ _), ← mul_pow, ← mu g γ s r]
    exact (e _).symm.trans ((w952881 k ((l g).2 ⟨γ, s, r⟩) x).trans (e x))
  · obtain ⟨r, c, g, w674330, w399631⟩ := (o.w357546 N n _ p').1 ⟨(w902096 D).mul_mem (w437510 G k.1) ((w902096 D).pow_mem w367541 (T.k * n)), fun γ s y t => by
      obtain ⟨g, r⟩ := (o.inj.2 _).2 (w508714 s)
      obtain ⟨γ', s', r'⟩ := (l g).1 (q g γ s r)
      obtain ⟨x, rfl⟩ := o.im.1.ge t
      have a := w908106 g γ' s' r' _ t
      have b := k.2 γ' s' _ (w296547 (o := o) h x)
      have c := w030712 _ (w719578 (o := o) (g • x))
      rw [← w698027 r', ← zc, v749107, v749107, eq_div_of_mul_eq (w030712 _ t) a] at b
      rw [← zc, ← w149260, show w277309 γ.1 = o.mat g from r.symm, show w234091.w277309 γ.1 = o.mat g from r.symm]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, ← o.eqv, b, div_pow, mul_pow, inv_pow]; field_simp⟩
    have e : ∀ x, (τ x / j (o.pr x) ^ T.k) ^ n * G (v749107 o α x) = ∑ i, c i * T.ev x (g i) := fun x => by
      simp only [fun i => ev (w674330 i).1 x, mul_left_comm (c _), ← Finset.mul_sum, ← w399631 _ (w719578 x), Pi.mul_apply, Pi.pow_apply,
        Pi.inv_apply, v749107, pow_mul]; ring
    refine ⟨_, w088376 e (fun a s x => ?_) Λ, w546397 _ fun i => (w674330 i).1, fun x t => ?_⟩
    · obtain ⟨γ, s, r⟩ := (l a).1 s
      rw [w698027 r, k.2 γ s _ (w296547 h x), mu a γ s r x, mul_pow, pow_mul, mul_assoc]
    · rw [e, map_sum, map_sum, AddSubmonoidClass.coe_finset_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, mul_comm (c i)]
      exact (mul_comm _ _).trans (congrArg Subtype.val (Λ.map_smul ⟨_, mem_algebraicClosure_iff.2 (w873009 t (g i))⟩ (c i))).symm
omit h
theorem v191408 (w109143 : w810138.F.w410957) (w924829 : F.w311857) (w059456 : F.w406020) (w858088 : F.w600746) (hx : v568754.w444342) (w632206 : w868753) : w968467 := by
  classical
  rintro T D D' o α C M₀ m M w ⟨d, h⟩ p₀ t₀ is p t wt A l
  obtain ⟨μ, w310890, mu⟩ := w636148 h w632206 m p l
  let v : w295602 D'.n ℝ → (Fin T.k → Fin (C.r M)) → ℂ := fun y I => ∏ i, C.θ M y (I i)
  have w357546 : ∀ I, D'.w387038 M (T.k * w) (v · I) := fun I => mul_comm w _ ▸ (wt.2 _ _).2 ⟨_, v387606 ℂ I, fun y _ => by simp [v]⟩
  have v0 : ∀ y ∈ D'.X, ∃ J, v y J ≠ 0 ∧ (D'.w296332 y → ∀ I, v y I / v y J ∈ w340002) := fun y k =>
    let ⟨i, n⟩ := Function.ne_iff.1 ((C.base M p t).1.model.ne y k)
    ⟨fun _ => i, Finset.prod_ne_zero_iff.2 fun _ _ => n, fun c I => Finset.prod_div_distrib (G := ℂ) _ _ ▸
      prod_mem fun _ _ => w234091.v747052.w183156 w109143 w059456 w858088 C p t c _ _⟩
  have w022064 := fun y (c : D'.w296332 y) => w798962 h p₀ t₀ is c.1 (w234091.v747052.w183156 w109143 w059456 w858088 C p₀ t₀ c)
  obtain ⟨y₀, c₀⟩ : ∃ y, D'.w296332 y := by_contra fun n =>
    one_ne_zero (w699834 w059456 hx (one_mem (w902096 D')) (fun y c => (n ⟨y, c⟩).elim) _ w964983.P.w350410)
  obtain ⟨x₀, rfl, r₀⟩ := w022064 y₀ c₀
  obtain ⟨I₀, n₀, -⟩ := v0 _ c₀.1
  obtain ⟨Λ, n₁⟩ := Module.Projective.exists_dual_ne_zero w340002 (mul_ne_zero (pow_ne_zero w (w310890 x₀)) n₀)
  choose b w747348 w583709 w462446 using fun I => (mu w).2 _ (w357546 I) Λ
  choose G w979360 G2 using fun I => (mu w).1 _ (w747348 I) (w583709 I)
  have par : ∀ I J, ∀ y ∈ D'.X, G I y * v y J - G J y * v y I = 0 := fun I J => w699834 w059456 hx
    (sub_mem ((w902096 D').mul_mem (w979360 I).1 (w357546 J).1) ((w902096 D').mul_mem (w979360 J).1 (w357546 I).1)) fun y c => by
      obtain ⟨x, rfl, r⟩ := w022064 y c
      obtain ⟨K, n, q⟩ := v0 _ c.1
      have e : ∀ I, μ x ^ w * G I (v749107 o α x) = v (v749107 o α x) I / v (v749107 o α x) K * Λ (μ x ^ w * v (v749107 o α x) K) := fun I => by
        rw [← G2, w462446 I x r]
        refine (congrArg (fun s => (Λ s).1) ?_).trans (congrArg Subtype.val (Λ.map_smul ⟨_, q c I⟩ _))
        change _ = _ / _ * _
        field_simp
      refine mul_left_cancel₀ (pow_ne_zero w (w310890 x)) ?_
      simp only [Pi.sub_apply, Pi.mul_apply, mul_sub, ← mul_assoc, e]; ring
  choose a ha using fun I => show ∃ a : _ → ℂ, ∀ y ∈ D'.X, a ⬝ᵥ v y = G I y by
    obtain ⟨P, k, e⟩ := (wt.2 _ _).1 (mul_comm w _ ▸ w979360 I)
    obtain ⟨ι, _, c, J, rfl⟩ := w086941 k
    exact ⟨∑ i, Pi.single (J i) (c i), fun y q => by simp [e y q, sum_dotProduct, v]⟩
  obtain ⟨s, hs⟩ : ∃ s, ∀ I, ∀ y ∈ D'.X, G I y - s * v y I = 0 := by_contra fun n => by
    choose I hI using fun s => not_forall.1 (not_exists.1 n s)
    obtain ⟨s, q⟩ := w109936 w924829 (Module.End.finite_hasEigenvalue (Matrix.of a).mulVecLin).toFinset _ (fun s =>
      sub_mem (w979360 (I s)).1 ((w902096 D').smul_mem (w357546 (I s)).1 s)) fun y k => by
        obtain ⟨J, n, -⟩ := v0 y k
        have e : ∀ I, G I y = G J y / v y J * v y I := fun I => by rw [div_mul_eq_mul_div, eq_div_iff n, ← sub_eq_zero, par I J y k]
        exact Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2
          (_root_.funext fun I => (ha I y k).trans (e I)), fun z => n (congrFun z J)⟩)) (sub_eq_zero.2 (e _))
    exact hI s q
  have e : ∀ x I, T.ev x (b I) = v (v749107 o α x) I * (s * μ x ^ w) := fun x I => by
    rw [G2, sub_eq_zero.1 (hs I _ (w296547 h x))]; ring
  have s0 : s ≠ 0 := fun z => n₁ (Subtype.ext ((w462446 I₀ x₀ r₀).symm.trans (by simp [e, z])))
  refine ⟨b, fun x => s * μ x ^ w, fun I => ⟨w583709 I, w747348 I, fun x => ⟨mul_ne_zero s0 (pow_ne_zero _ (w310890 x)), (e x I).trans (mul_comm _ _)⟩⟩,
    fun j f k dg => ?_⟩
  obtain ⟨G, g1, g2⟩ := (mu _).1 f k dg
  obtain ⟨P, k, q⟩ := (wt.2 (j * T.k) G).1 (by rwa [← mul_assoc, mul_comm])
  obtain ⟨Q, k', q'⟩ := w644741 k
  have : (T.ev · f) = (s ^ j)⁻¹ • aeval (fun I x => T.ev x (b I)) Q := _root_.funext fun x => by
    simp only [Pi.smul_apply, w242124, e, w176056 k', g2, q _ (w296547 h x), v, q', smul_eq_mul, mul_pow, pow_mul, coe_aeval_eq_eval, aeval_eq_eval]
    field_simp
  obtain ⟨ι, _, c, J, rfl⟩ := w086941 k'
  obtain ⟨P, w674330, w399631⟩ := (Submodule.span_eq ((homogeneousSubmodule _ w340002 j).map (aeval b).toLinearMap)).le (w092776 (f := f) (by
    rw [this, map_sum]
    refine Submodule.smul_mem _ _ (sum_mem fun i _ => ?_)
    rw [← smul_eq_C_mul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, v387606 w340002 (J i), rfl⟩, by ext x; simp⟩)))
  exact ⟨P, w674330, w399631.symm⟩

end w581521.v132643.B

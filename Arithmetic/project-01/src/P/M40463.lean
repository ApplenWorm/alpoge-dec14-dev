import P.M74852
import P.M31542

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.w546555
open w901613.K w901613.T
open E291425 (w687479 w042895)
open MvPolynomial hiding funext
open Matrix hiding map
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul

theorem w205254 (g : ℕ → GL (Fin 3) w687479) :
    ∃ G : GL (Fin 3) Q, ∀ y, ∀ᶠ n in w769829, v821038 n (G.1 *ᵥ y) = (g n).1 *ᵥ v821038 n y := by
  obtain ⟨G, e⟩ : ∃ G : Matrix (Fin 3) (Fin 3) Q, ∀ y, ∀ᶠ n in w769829, v821038 n (G *ᵥ y) = (g n).1 *ᵥ v821038 n y :=
    ⟨of fun i j => w656176 w687479 fun n => (g n).1 i j, fun y => (eventually_all.2 fun i => w893990
      (f := ∑ j, (fun n => (g n).1 i j) * w460362 (y j)) (Eq.trans (Finset.sum_congr rfl fun j _ => by
        rw [map_mul, show w656176 w687479 (w460362 (y j)) = y j from w370679 _]; rfl) (map_sum (w656176 w687479) _ _).symm)).mono
      fun n h => funext fun i => (h i).trans (Finset.sum_apply _ _ _)⟩
  obtain ⟨G, rfl⟩ : IsUnit G := mulVec_injective_iff_isUnit.1 fun y y' h => funext fun i => w649216.2
    (((e y).and (e y')).mono fun n a => congrFun (mulVec_injective_iff_isUnit.2 (g n).isUnit
      (a.1.symm.trans ((congrArg (v821038 n) h).trans a.2))) i)
  exact ⟨G, e⟩

theorem w653564 (den : w885523.w277387) (w443008 : w885523.w453472) (w589363 : w205635) : w647705 := fun δ S f w768789 A B hA hB dg z hz z' hz' => by
  obtain ⟨g, hg⟩ := w205254 fun n => (S.d n).g
  have p : v010796 (fun n => (S.d n).D) fun n => (S.d n).U := .of_forall fun n => ⟨(S.d n).v207317, (S.d n).one.2⟩
  have ap : ∀ a (y : Fin 3 → Q), ∀ᶠ n in w769829, v821038 n (f.v987712^[a] y) = ((S.d n).f.up (S.d n).σ)^[a] (v821038 n y) := fun a y => by
    filter_upwards [w768789.pow a, eventually_all.2 fun i => S.w819413 y ((f.pow a).F i)] with n u v
    rw [← f.w529610, ← u]
    exact funext v
  obtain ⟨G, w605166, w882648, p1, p2⟩ : ∃ G : v514832 Q 2, w042895 G ∧ w885523.w231743 (v229546 (fun n => (S.d n).D) fun n => (S.d n).U) G ∧
      (∀ y, eval (g.1 *ᵥ y) G = 0 → eval (g.1 *ᵥ f.v987712 y) G = 0) ∧ ∀ y, aeval y (A * B) = 0 → eval (g.1 *ᵥ y) G = 0 := by
    obtain ⟨_, ⟨G, w979360, G2⟩, p1, p2⟩ := w926632 (g := g) den w443008 (w819586 p) f (S.two.trans_eq w768789.1.symm)
      (fun y a b w085426 e i j => (w503849 p).2 (w527224.v964276 p ⟨1, by
        filter_upwards [hg y, ap a y, ap b y] with n u v w
        rw [u]
        exact ((S.d n).flat _ ⟨b, a, 1, w085426, by rw [← v, ← w, e, one_smul]⟩).trans (le_mul_of_one_le_left
          (zero_le_one.trans (S.d n).one.2) (by simpa using (S.d n).v207317))⟩ i j)) (A * B)
      (mul_ne_zero hA.1.1 hB.1.1) fun E a b => (a.dvd_or_dvd b).elim (hA.2 E a) (hB.2 E a)
    exact ⟨_, (w042895.w647353 (w979360.2.map _) ((map_ne_zero_iff _ (map_injective _ (RingHom.injective _))).2 w979360.1)).1,
      fun α => by rw [coeff_map]; exact Subtype.prop _, fun y a => (G2 _).2 (p1 y ((G2 y).1 a)), fun y a => (G2 y).2 (p2 y a)⟩
  obtain ⟨c', hc'⟩ := w254221 p (z := fun α : G.support => G.coeff α) fun α => w882648 α
  have key : ∀ y, eval (g.1 *ᵥ y) G = 0 ↔ ∀ᶠ n in w769829, eval ((S.d n).g.1 *ᵥ v821038 n y) (v387518 n G) = 0 := fun y =>
    w712243.trans (eventually_congr ((hg y).mono fun n h => by rw [h]))
  have inv := w601926 (p := fun n y => eval ((S.d n).g.1 *ᵥ y) (v387518 n G) = 0 →
      eval ((S.d n).g.1 *ᵥ (S.d n).f.up (S.d n).σ y) (v387518 n G) = 0) fun y => Ultrafilter.eventually_imp.2 fun h =>
    (((key _).1 (p1 y ((key y).2 h))).and (ap 1 y)).mono fun n a =>
      (congrArg (fun x => eval ((S.d n).g.1 *ᵥ x) (v387518 n G)) a.2).symm.trans a.1
  have sub := w601926 (p := fun n y => eval y (S.v888293 n (A * B)) = 0 → eval ((S.d n).g.1 *ᵥ y) (v387518 n G) = 0) fun y =>
    Ultrafilter.eventually_imp.2 fun h => (key y).1 (p2 y (S.v754373.2 h))
  have ev : ∀ z ∈ S.Y 0, ∀ᶠ n in w769829, ∃ t : v954643 w687479 1, t ≠ 0 ∧ v156560 t ≤ (S.d n).τ ∧
      w460362 (algebraMap S.v760515 Q (eval (z ∘ .inl) A)) n = eval t (bind₁ (S.ι n 0) (S.v888293 n A)) ∧
      w460362 (algebraMap S.v760515 Q (eval (z ∘ .inl) B)) n = eval t (bind₁ (S.ι n 0) (S.v888293 n B)) := fun z hz => by
    filter_upwards [hz, S.w819413 (fun i => (z (.inl i) : Q)) A, S.w819413 (fun i => (z (.inl i) : Q)) B, S.w381502 0 0]
      with n u a b l
    obtain ⟨t, x, e⟩ := u
    obtain ⟨t0, t1⟩ := (S.d n).low _ (by omega) t x
    rw [show v821038 n (fun i => (z (.inl i) : Q)) = fun i => eval ((S.d n).σ ∘ t) (S.ι n 0 i) from
      funext fun i => congrFun e (.inl i), ← w979088] at a b
    exact ⟨_, fun w => t0 (funext fun i => (map_eq_zero _).1 (congrFun w i)), (w901613.X.w787510 _ _).trans_le t1,
      (congrArg (w460362 · n) (S.v063837 _ A)).trans a, (congrArg (w460362 · n) (S.v063837 _ B)).trans b⟩
  obtain ⟨c, hc⟩ := w589363 δ G.totalDegree S.two
  have i := w497977.v011996
  have k := w497977.const
  obtain ⟨C, hC⟩ := ((i.mul (k A.totalDegree)).mul ((k 2).add ((k 4).mul ((k 1).add (((k c).mul (i.pow c)).mul
    ((k 1).add ((k c').mul (i.pow c')))))))).v958648
  refine Subfield.mem_comap.2 ((w503849 S.w989948).2 ⟨C, ?_⟩)
  rw [map_div₀, map_mul, map_mul]
  have e1 := ev z hz
  have e2 := ev z' hz'
  generalize algebraMap S.v760515 Q (eval (z ∘ .inl) A) = x1 at e1 ⊢
  generalize algebraMap S.v760515 Q (eval (z ∘ .inl) B) = w838305 at e1 ⊢
  generalize algebraMap S.v760515 Q (eval (z' ∘ .inl) A) = w862646 at e2 ⊢
  generalize algebraMap S.v760515 Q (eval (z' ∘ .inl) B) = w023185 at e2 ⊢
  filter_upwards [e1, e2, w619641 (x1 * w023185) (w838305 * w862646), w256264 x1 w023185, w256264 w838305 w862646, inv, sub, hc',
    w683442 (τ := Fin 3) (K := w687479), w477376 w605166, w696765 G, w399698 c, S.w381502 0 G.totalDegree, S.w454079 A B]
    with n e1 e2 r1 r2 w080042 inv sub hc' co w733864 dq cn lv w085426
  obtain ⟨t, t0, t1, a1, a2⟩ := e1
  obtain ⟨t', s0, s1, a3, w560602⟩ := e2
  obtain ⟨w565506, w383021⟩ := (S.d n).one
  rw [r1, r2, w080042, a1, a2, a3, w560602]
  refine (w129254 (H := (S.d n).τ + c * ((S.d n).D : ℝ) ^ c * ((S.d n).τ + ((S.d n).U + c' * ((S.d n).D : ℝ) ^ c' *
    (S.d n).U) / (δ : ℝ) ^ (S.d n).J)) ((S.w812942 hA.1.2 n).aeval _ (S.v780494 n 0).hom.1)
    ((S.w812942 (dg ▸ hB.1.2) n).aeval _ (S.v780494 n 0).hom.1) (fun r w => (hc n _ cn _ _ (S.w499190 n 0) 0 r w733864 dq.le inv
      (le_trans (le_of_eq_of_le (congrArg v156560 (funext fun α => co G α)) (w901613.X.w130219 (fun α : (v387518 n G).support =>
        (⟨α, mem_support_iff.2 (w149641 (mem_support_iff.1 α.2))⟩ : G.support)) (v821038 n fun α => G.coeff α))) hc') (Nat.zero_le _) lv.2.2
      (sub _ ?_)).trans (le_add_of_nonneg_left (by positivity))) t0 s0 (t1.trans (le_add_of_nonneg_right (by positivity)))
    (s1.trans (le_add_of_nonneg_right (by positivity)))).trans ?_
  · rw [w085426, map_mul, Function.iterate_zero_apply, ← w331151, ← w331151]
    exact w
  replace hC : ((S.d n).D * A.totalDegree * (2 + 4 * (1 + c * (S.d n).D ^ c * (1 + c' * (S.d n).D ^ c'))) : ℝ) ≤
      C * (S.d n).D ^ C := by exact_mod_cast hC _ (S.d n).v207317
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by positivity))
  rw [mul_assoc (_ * _ : ℝ) (2 + _), Nat.cast_mul, add_div, mul_div_assoc]
  have w492572 : 0 ≤ (S.d n).U / (δ : ℝ) ^ (S.d n).J := by positivity
  have w214124 : 0 ≤ c * ((S.d n).D : ℝ) ^ c * (c' * ((S.d n).D : ℝ) ^ c') * (S.d n).τ := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((S.d n).C.le _ (by omega))) (Nat.cast_nonneg _))
    (by nlinarith) (by positivity) (by positivity)
theorem w515636 : w095881 := fun _ => w653564

end w901613.w546555

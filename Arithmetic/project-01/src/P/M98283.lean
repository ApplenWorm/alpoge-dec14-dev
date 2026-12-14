import P.M62199
noncomputable section
open Filter Topology UniformSpace
open scoped InnerProductSpace
open w341306 w341306.w776185
namespace w675311.w776185
namespace w074002
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
def w697814 : (S →L[ℂ] S) →ₐ[ℂ] Module.End ℂ S where
  toFun := v676901
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
theorem v337716 (x : S →L[ℂ] S) (s : S) : x.completion (s : Completion S) = (x s : S) := by simp
theorem w040872 (x y : S →L[ℂ] S) (u : Completion S) : (x * y).completion u = x.completion (y.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (x * y).completion.continuous (x.completion.continuous.comp y.completion.continuous)
  | ih a => rw [v337716, v337716, v337716]; rfl
theorem v537254 (pl : w580170) (w492569 : w085210) (w743629 : w115054) (w222759 : w990077) (P : w189363 S) (w794211 : P.w652286) {r : ℕ} {b : Fin r → Completion S}
    (fb : P.w012146 b) {n k : ℕ} (w129223 : w409929 n (P.N - P.h)) (w889255 : w409929 n (P.N + P.h)) {a : S} (ha : (a : Completion S) ∈ P.w712746ᗮ)
    (h0 : P.w199037 a = 0) (h1 : v780494 n 1 (P.N - P.h) a = a) (h2 : v780494 n k (P.N + P.h) a = a)
    (reg : ∀ u, w189363.w977758 P.w199037 u a → (v780494 n 0 (P.N - P.h)).completion u = u → ∃ s : S, (s : Completion S) = u ∧ P.w199037 s = a) :
    ∃ s : S, (s : Completion S) ∈ P.w712746ᗮ ∧ P.w199037 s = a ∧ v780494 n 0 (P.N - P.h) s = s ∧ v780494 n k (P.N + P.h) s = s := by
  obtain ⟨w919495, -, -, -, -, -, hm, -, w502155, -, w132972, -⟩ := w492569 S P w794211.1
  obtain ⟨-, -, m1, -, -, -, -, w066881, -⟩ := w222759 S P w794211 r b fb
  unfold w654877 at w502155 w132972
  have nm : P.N ∈ P.v784864 := Algebra.subset_adjoin (Set.mem_insert _ _)
  have w374330 : ∀ j, ∀ y ∈ P.v784864, ∀ u ∈ P.w712746ᗮ, (v780494 n j y).completion u ∈ P.w712746ᗮ := fun j y hy u hu => (w066881 _).2.2.1 (by
    rw [(m1 (v780494 n j y) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hy) (Polynomial.aeval_mem_adjoin_singleton ℂ y))).2 u, (w066881 u).2.2.2 hu,
      Matrix.mulVec_zero])
  have f670928 : ∀ j (y : S →L[ℂ] S), v780494 n j (v676901 y) = v676901 (v780494 n j y) := fun j y => Polynomial.aeval_algHom_apply w697814 y _
  have w362677 : w654877 (v676901 (P.N - P.h)) P.w199037 (-2) := by
    show (v676901 P.N - v676901 P.h) * P.w199037 - P.w199037 * (v676901 P.N - v676901 P.h) = _
    rw [sub_mul, mul_sub, sub_sub_sub_comm, w502155, w132972, ← sub_smul]
    norm_num
  have w812121 : v676901 (P.N + P.h) * P.w199037 = P.w199037 * v676901 (P.N + P.h) := sub_eq_zero.1 (by
    show (v676901 P.N + v676901 P.h) * P.w199037 - P.w199037 * (v676901 P.N + v676901 P.h) = _
    rw [add_mul, mul_add, add_sub_add_comm, w502155, w132972, ← add_smul, neg_add_cancel, zero_smul])
  have w281688 : w409929 n (v676901 (P.N - P.h)) := (Polynomial.aeval_algHom_apply w697814 (P.N - P.h) _).trans ((congrArg w697814 w129223).trans (map_zero _))
  have w427540 : ∀ s, v780494 n 1 (P.N - P.h) (P.w199037 s) = P.w199037 (v780494 n 0 (P.N - P.h) s) := fun s => by
    have := (((pl _ n _).2.2.1 w281688).2.2.2.2.2.2.1 _ w362677).2.1 0
    rw [f670928, f670928] at this
    exact LinearMap.congr_fun this s
  have w490702 : ∀ s, v780494 n k (P.N + P.h) (P.w199037 s) = P.w199037 (v780494 n k (P.N + P.h) s) := fun s => by
    have := ((pl _ n _).1 _ _ w812121).1 k
    rw [f670928] at this
    exact LinearMap.congr_fun this s
  have w902915 : Commute P.N P.h := w794211.1.sl.w921594 ▸ (w794211.1.w098477.mul_right w794211.1.w559121).sub_right (w794211.1.w559121.mul_right w794211.1.w098477)
  have w085426 : Commute (P.N + P.h) (P.N - P.h) := ((Commute.refl _).sub_right w902915).add_left (w902915.symm.sub_right (Commute.refl _))
  have cm := ((pl _ n _).1 _ _ (((pl _ n _).1 _ _ w085426.eq).1 k).symm).1 0
  have iA := (((pl _ n _).2.2.1 w129223).1 0 0).trans (if_pos rfl)
  have w571457 := (((pl _ n _).2.2.1 w889255).1 k k).trans (if_pos rfl)
  obtain ⟨u, hu, s, s1, s2⟩ := w743629 S P w794211 a ha (P.w199037, P.w277698) (.tail _ (.tail _ (.head _))) fun s => by
    rw [Completion.inner_coe]
    exact (w919495.adj.symm s a).trans (by rw [h0, inner_zero_right])
  obtain ⟨t, t1, t2⟩ := reg ((v780494 n 0 (P.N - P.h)).completion u) ⟨fun j => v780494 n 0 (P.N - P.h) (s j),
    (((v780494 n 0 (P.N - P.h)).completion.continuous.tendsto u).comp s1).congr fun j => v337716 _ _, by
      have := ((v780494 n 1 (P.N - P.h)).completion.continuous.tendsto _).comp s2
      rw [v337716, h1] at this
      exact this.congr fun j => (v337716 _ _).trans (congrArg _ (w427540 _))⟩ (by rw [← w040872, iA])
  have w823203 : v780494 n 0 (P.N - P.h) t = t := Completion.coe_injective S (by rw [← v337716, t1, ← w040872, iA])
  refine ⟨v780494 n k (P.N + P.h) t, ?_, by rw [← w490702, t2, h2], ?_, ContinuousLinearMap.ext_iff.1 w571457 t⟩
  · rw [← v337716, t1]
    exact w374330 _ _ (add_mem nm hm) _ (w374330 _ _ (sub_mem nm hm) _ hu)
  · exact (ContinuousLinearMap.ext_iff.1 cm t).trans (congrArg (fun v => v780494 n k (P.N + P.h) v) w823203)
end w074002

theorem w050122 : w623878 → v703907 → w614078 := by
  intro H reg n V _ _ _ G Z K k a ha ty loc
  obtain ⟨w802905, -, -, -, -, -, w538570, -, w179563⟩ := H.w655658 n V G Z K
  obtain ⟨g1, g2, w731638, -⟩ := H.w914779 n V G
  obtain ⟨w794211, b, fb⟩ := (H.w254642 n V G Z).2 K
  have w466947 : K.w140551 K.P.N fun _ => G.N := w802905 _ ((H.w033410 n V G Z).2.2.2.1 _ (.head _))
  have w877789 : K.w140551 K.P.h fun _ => G.h := w802905 _ ((H.w033410 n V G Z).2.2.2.1 _ (.tail _ (.head _)))
  have w435247 : K.w140551 (K.P.N - K.P.h) fun _ => G.N - G.h := fun s x => by
    rw [ContinuousLinearMap.sub_apply, map_sub, Pi.sub_apply, w466947, w877789, ContinuousLinearMap.sub_apply]
  have w158012 : K.w140551 (K.P.N + K.P.h) fun _ => G.N + G.h := fun s x => by
    rw [ContinuousLinearMap.add_apply, map_add, Pi.add_apply, w466947, w877789, ContinuousLinearMap.add_apply]
  have w779923 : ∀ X (T : V →L[ℂ] V), K.w140551 X (fun _ => T) → w409929 n T → w409929 n X := fun X T h g =>
    ContinuousLinearMap.ext fun s => K.inj (funext fun x => (w538570 _ _ _ h s x).trans
      ((ContinuousLinearMap.ext_iff.1 g _).trans (congrFun (map_zero K.ι) x).symm))
  have h1 : v780494 n 1 (K.P.N - K.P.h) a = a := K.inj (funext fun x => (w538570 _ _ _ w435247 a x).trans (ty x).1)
  have h0 : K.P.w199037 a = 0 := K.inj (funext fun x => by
    obtain ⟨c, f, hc, hx, ev⟩ := loc x
    have e : fderiv ℝ (G.w317159 f) (c x) = fderiv ℝ (G.rep (K.ι a) c) (c x) := EventuallyEq.fderiv_eq (ev.mono fun y h => h.2.2)
    have z := (H.w926895 n V G f _ ev.self_of_nhds.1).2.2.2.1
    have e' : G.w317159 (G.rep (K.ι a) c) (c x) = G.w317159 (G.w317159 f) (c x) := Finset.sum_congr rfl fun j _ => by rw [v024928, v024928, e]
    rw [(((H.D2 n V G Z).1 (K.ι (K.P.w199037 a)) x).2 c ((H.D1 n Z).1 c hc).1 hx).1, (w179563 c a hc _ (c.map_source hx)).1, e', z, map_zero, map_zero]
    rfl)
  obtain ⟨s, s1, s2, w624511, w886459⟩ := w074002.v537254 H.A1 H.w971503 H.w553107 H.w399263 K.P w794211 fb (w779923 _ _ w435247 g1) (w779923 _ _ w158012 g2) ha h0 h1
    (K.inj (funext fun x => (w538570 _ _ _ w158012 a x).trans (ty x).2)) fun u l p => reg n V G Z K u a l p h1 loc
  exact ⟨s, s1, s2, fun x => ⟨(w731638 _).1 ((w538570 _ _ _ w435247 s x).symm.trans (congrFun (congrArg K.ι w624511) x)),
    (w538570 _ _ _ w158012 s x).symm.trans (congrFun (congrArg K.ι w886459) x)⟩⟩
end w675311.w776185

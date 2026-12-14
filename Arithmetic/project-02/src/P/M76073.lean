module
public import P.M82058

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w590141
open MvPolynomial TrivSqZeroExt w732178
variable {k : Type} [Field k] {L : Type} [Field L] [Algebra k L]

def w106970 (D : Derivation k L L) : DualNumber L →ₐ[k] DualNumber (DualNumber L) :=
  w520163 (AlgHom.id k _) (fun u => inl (D u.fst) + inr (D u.snd)) (fun a b => by ext <;> simp <;> ring)
    (fun a b => by ext <;> simp [D.leibniz, smul_eq_mul] <;> ring) (fun c => by ext <;> simp [algebraMap_eq_inl'])

def w076559 (D' : Derivation k L L) : DualNumber L →ₐ[k] DualNumber (DualNumber L) :=
  w520163 ((w965472 D').comp (fstHom k L L)) (fun u => w965472 D' u.snd) (fun a b => by simp)
    (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem w758899 (D : Derivation k L L) :
    (w106970 D).comp (inlAlgHom k L L) = (w542889 L).comp (w965472 D) :=
  AlgHom.ext fun t => by ext <;> simp [w106970, w279527, w633054, w198585]

theorem w137299 (D' : Derivation k L L) :
    (w076559 D').comp (inlAlgHom k L L) = (inlAlgHom k (DualNumber L) (DualNumber L)).comp (w965472 D') :=
  AlgHom.ext fun t => by ext <;> simp [w076559, w633054, w198585]

theorem w181495 :
    (inlAlgHom k (DualNumber L) (DualNumber L)).comp (inlAlgHom k L L) = (w542889 L).comp (inlAlgHom k L L) :=
  AlgHom.ext fun t => by ext <;> simp [w279527]

end w590141

open MvPolynomial TrivSqZeroExt w732178 w590141 in
theorem w292743 : w590141 := by
  intro k _ r ι ρ T o e c h0 ht hc L _ _ b x hb hxb w987718 a D D'
  obtain ⟨P, hP⟩ := T.w360555 hb hxb w987718
  have w399197 : ∀ D : Derivation k L L, T.w588642 (T.map (w965472 D) P - T.map (inlAlgHom k L L) P) o
      fun a => inl (algebraMap k L (e a)) + inr (∑ l, aeval x (c a b l) * D (x l)) := fun D =>
    hc L b x (fun l => D (x l)) _ _ (T.w787525 _ hP) (T.w787525 _ hP)
  have hQ' : T.w588642 (T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (w965472 D') P)) b
      fun l => inl (w965472 D' (x l)) := T.w787525 _ (T.w787525 _ hP)
  have hP1 : T.w588642 (T.map (w106970 D) (T.map (w965472 D') P)) b
      fun l => inl (w965472 D' (x l)) + inr (inl (D (x l)) + inr (D (D' (x l)))) :=
    w581839 T (T.w787525 _ (T.w787525 _ hP)) (by funext l; ext <;> simp [w106970, w633054, w198585])
  have hP2 : T.w588642 (T.map (w076559 D') (T.map (w965472 D) P)) b
      fun l => inl (w965472 D' (x l)) + inr (w965472 D' (D (x l))) :=
    w581839 T (T.w787525 _ (T.w787525 _ hP)) (by funext l; ext <;> simp [w076559, w633054, w198585])
  have h12 := w990043 T h0 ht (hc _ b _ _ _ _ hP1 hQ') (hc _ b _ _ _ _ hP2 hQ')
  rw [sub_sub_sub_cancel_right] at h12
  have hX1 : T.w588642 (T.map (swap L) (T.map (w106970 D) (T.map (w965472 D') P - T.map (inlAlgHom k L L) P))) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) +
        inr (inl (∑ l, aeval x (c a b l) * D' (x l)) + inr (D (∑ l, aeval x (c a b l) * D' (x l)))) :=
    w581839 T (T.w787525 _ (T.w787525 _ (w399197 D')))
      (by funext a; ext <;> simp [v478785, w106970, w633054, algebraMap_eq_inl'])
  have hX2 : T.w588642 (T.map (swap L) (T.map (inlAlgHom k (DualNumber L) (DualNumber L))
      (T.map (w965472 D') P - T.map (inlAlgHom k L L) P))) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) + inr (inl (∑ l, aeval x (c a b l) * D' (x l))) :=
    w581839 T (T.w787525 _ (T.w787525 _ (w399197 D'))) (by funext a; ext <;> simp [v478785, algebraMap_eq_inl'])
  have w666438 := w581839 T (T.w787525 (swap L) (w990043 T h0 ht hX1 hX2))
    (show _ = fun a => inl (algebraMap k (DualNumber L) (e a)) +
      inr (inr (D (∑ l, aeval x (c a b l) * D' (x l)))) by
        funext a; ext <;> simp [v478785, algebraMap_eq_inl'])
  rw [map_sub, w370866 T (swap L) (swap L) (AlgHom.id k _) (fun s => by ext <;> simp [v478785]),
    w370866 T (swap L) (swap L) (AlgHom.id k _) (fun s => by ext <;> simp [v478785]), T.map_id,
    T.map_id] at w666438
  have w555566 : T.w588642 (T.map (w076559 D') (T.map (w965472 D) P - T.map (inlAlgHom k L L) P)) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) +
        inr (inl (∑ l, aeval x (c a b l) * D (x l)) + inr (D' (∑ l, aeval x (c a b l) * D (x l)))) :=
    w581839 T (T.w787525 _ (w399197 D))
      (by funext a; ext <;> simp [w076559, w633054, w198585, algebraMap_eq_inl'])
  have w284504 : T.w588642 (T.map (w542889 L) (T.map (w965472 D) P - T.map (inlAlgHom k L L) P)) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) + inr (inl (∑ l, aeval x (c a b l) * D (x l))) :=
    w581839 T (T.w787525 _ (w399197 D)) (by funext a; ext <;> simp [w279527, algebraMap_eq_inl'])
  have hV := w990043 T h0 ht w666438 (w990043 T h0 ht w555566 w284504)
  have e1 : T.map (w106970 D) (T.map (inlAlgHom k L L) P) = T.map (w542889 L) (T.map (w965472 D) P) := by
    rw [T.map_map, T.map_map, w758899]
  have e2 : T.map (w076559 D') (T.map (inlAlgHom k L L) P) =
      T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (w965472 D') P) := by
    rw [T.map_map, T.map_map, w137299]
  have w694113 : T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (inlAlgHom k L L) P) =
      T.map (w542889 L) (T.map (inlAlgHom k L L) P) := by
    rw [T.map_map, T.map_map, w181495]
  have w557215 : T.map (w106970 D) (T.map (w965472 D') P - T.map (inlAlgHom k L L) P) -
      T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (w965472 D') P - T.map (inlAlgHom k L L) P) -
      (T.map (w076559 D') (T.map (w965472 D) P - T.map (inlAlgHom k L L) P) -
        T.map (w542889 L) (T.map (w965472 D) P - T.map (inlAlgHom k L L) P)) =
      T.map (w106970 D) (T.map (w965472 D') P) - T.map (w076559 D') (T.map (w965472 D) P) := by
    simp only [map_sub, e1, e2, w694113]; abel
  rw [w557215] at hV
  have key := congrArg (fun u => u.snd.snd) (congrFun (w481810 T hV h12) a)
  simp only [w902530] at key
  simp [w198585, TrivSqZeroExt.snd_sum, Derivation.commutator_apply, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at key ⊢
  clear * - key
  linear_combination key

end w387988.w430892

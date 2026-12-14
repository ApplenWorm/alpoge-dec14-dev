module
public import P.M82058

@[expose] public section

noncomputable section
namespace w387988.w430892.w732178
open MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : w424533 ρ)

def w772658 (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber R :=
  w520163 ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.snd.fst)
    (fun a b => by simp) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem w647397 (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    w772658 (k := k) R s = inl s.fst.fst + inr s.snd.fst := rfl

def v211985 (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber R :=
  w520163 ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.fst.snd + s.snd.fst)
    (fun a b => by simp; ring) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem v973204 (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    v211985 (k := k) R s = inl s.fst.fst + inr (s.fst.snd + s.snd.fst) := rfl

theorem w074795 {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.w588642 (0 : T.w300491 k) o e) {R : Type} [CommRing R]
    [Algebra k R] {P : T.w300491 (DualNumber R)} (h : T.w588642 P o fun a => inl (algebraMap k R (e a))) : P = 0 :=
  w666783 T h (w141892 T h0 _) (by funext a; simp [algebraMap_eq_inl'])

theorem w213176 {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.w588642 (0 : T.w300491 k) o e) : T.w764349 o e := by
  intro R _ _ m m' P Q hP hQ
  set Z := T.map (w542889 R) P + T.map (inlAlgHom k (DualNumber R) (DualNumber R)) Q
  have w019127 : T.map (fstHom k (DualNumber R) (DualNumber R)) Z = Q := by
    rw [map_add, w370866 T (inlAlgHom k (DualNumber R) (DualNumber R)) _ (AlgHom.id k _) (fun u => rfl), T.map_id,
      w370866 T (w542889 R) _ ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => by ext <;> simp [w279527])]
    rw [w074795 T h0 (w581839 T (T.w787525 _ hP) (by funext a; simp [algebraMap_eq_inl'])), zero_add]
  obtain ⟨z, hz⟩ := w534371 T (fstHom k (DualNumber R) (DualNumber R)) (fun u => ⟨inl u, rfl⟩)
    (fun s hs => w247241 hs) Z ⟨_, w019127 ▸ hQ⟩
  have h1 := w481810 T (w019127 ▸ T.w787525 _ hz) hQ
  have w081952 : T.map (w772658 R) Z = P := by
    rw [map_add, w370866 T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [w279527, w647397]),
      T.map_id, w370866 T _ _ ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => by ext <;> simp [w647397])]
    rw [w074795 T h0 (w581839 T (T.w787525 _ hQ) (by funext a; simp [algebraMap_eq_inl'])), add_zero]
  have h2 := w481810 T (w081952 ▸ T.w787525 _ hz) hP
  have hZ2 : T.map (v211985 R) Z = P + Q := by
    rw [map_add, w370866 T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [w279527, v973204]),
      w370866 T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [v973204]), T.map_id, T.map_id]
  refine w581839 T (hZ2 ▸ T.w787525 _ hz) (funext fun a => ?_)
  have e1 := congrFun h1 a
  have e2 := congrFun h2 a
  have w085608 : (z a).fst.fst = algebraMap k R (e a) := by
    simpa [w647397] using congrArg TrivSqZeroExt.fst e2
  have f1 : (z a).fst.snd = m' a := by simpa using congrArg TrivSqZeroExt.snd e1
  have f2 : (z a).snd.fst = m a := by simpa [w647397] using congrArg TrivSqZeroExt.snd e2
  ext
  · simp [v973204, w085608]
  · simp [v973204, f1, f2, add_comm]

end w387988.w430892.w732178

import P.M18050
import P.M81420

set_option autoImplicit false
noncomputable section
namespace w259781.w088164
open IntermediateField w955610 w803620 GT Set w740347.w196953.J
open Fintype (card)

theorem v956908 (w578665 : w259781.w097244) (w200640 : w259781.w307827) (w676138 : w803620.w846000) (w824676 : w803620.w999701) (w102785 : w803620.w866873) : w259781.w777587 := by
  intro Ω R _ _ _ _ ι _ J x hx w553964 _ _ _ q t n y D _ tb co _
  refine ⟨fun I I' L L' _ _ _ _ _ e' e α O _ => ?_, ?_, w578665 Ω R ι J x hx w553964 n y D co, fun m m0 r g hg => ?_⟩
  · refine congrArg (fun P : Prop => @ite ℕ P (Classical.propDecidable P) 1 0) (propext ⟨fun h i => ?_, fun h i => ?_⟩)
    · obtain ⟨i, rfl⟩ := e.surjective i
      exact (w523837 (α : L →+* L') O J (e' (e i) ∘ x)).2 (h i)
    · exact (w523837 (α : L →+* L') O J (e' (e i) ∘ x)).1 (h (e i))
  · obtain ⟨j, hj, x0⟩ := hx
    refine ⟨_, (fun i => x i / x j) ∘ (Fintype.equivFin ι).symm, fun O _ h => ?_⟩
    have o : w932892 J O.valuation x := ⟨j, hj, fun i => (v171196 O x0).2 (by simpa using h (Fintype.equivFin ι i))⟩
    exact if_pos fun _ => o
  choose U T h using fun i => w200640 Ω R n y D co ι J x hx m m0 (g i) (hg i).1 (hg i).2
  obtain ⟨l, b, -, hb⟩ := ((finite_range t).union (finite_iUnion fun i => (T i).finite_toSet)).fin_param
  refine ⟨l, b, fun I _ _ => ⟨card I + card (Fin q) * m + m, fun L _ _ _ _ e _ K D' w357546 O o π p => ?_⟩⟩
  obtain ⟨β, -, -, hβ⟩ := w549013 (algebraMap Ω L ∘ b) O
  have H1 := w017923 (algebraMap Ω L ∘ b) O
  have hc : ∀ c ∈ range t ∪ ⋃ i, (T i : Set Ω), O.valuation (algebraMap Ω L c) ≤ w803620.ht (algebraMap Ω L ∘ b) O := fun c hc => by
    obtain ⟨i, rfl⟩ := hb.ge hc
    exact w647261 (algebraMap Ω L ∘ b) O i
  have hT : ∀ i, ∀ c ∈ T i, O.valuation (algebraMap Ω L c) ≤ w803620.ht (algebraMap Ω L ∘ b) O := fun i c m => hc c (.inr (mem_iUnion.2 ⟨i, m⟩))
  choose u _ hu hu' using fun i => h (K i) (O.comap (e i : R →+* L))
  have dg : (Matrix.of fun a b => D' (.inl a) (algebraMap Ω L (t b))) = 1 := by
    ext a b
    exact (w357546.dual (.inl a) (.inl b)).trans (by simp [Matrix.one_apply])
  have w283160 := (w803620.w602138.v108763 tb co.w357546 e w357546.dual).2.2 t u
  rw [dg, Matrix.det_one, one_mul] at w283160
  obtain ⟨a, a'⟩ := v537254 w676138 w824676 w102785 w357546 o p (m := m) (algebraMap Ω L ∘ t) (fun i b => e i (u i b)) (fun i => e i (w707046 D (u i))) (fun i => e i (g (K i))) w283160
    (fun a => ⟨(map_ne_zero _).2 (tb.1.ne_zero a), hc _ (.inl ⟨a, rfl⟩)⟩) fun i => by
      have r := v159054 (e i) O H1 (hT _) (hu i)
      rwa [w526082, map_div₀, map_prod] at r
  refine v224196 p hβ H1 a fun h1 off => a' h1 fun i c => w096400 (e i : R →+* L) O (hu' i (fun c m => ?_) ((w523837 _ O J x).2 (off i)) c)
  exact (O.valuation_le_one_iff _).1 ((congrArg O.valuation ((e i).commutes c)).trans_le ((hT _ c m).trans_eq h1))
end w259781.w088164

import P.M21020
import P.M77925
import P.M46480
import P.M99357
import P.M95035
import P.M91952
import P.M84747

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.R
open Matrix Complex w581521.L w581521.LT w581521.E.w344946
open w926680 (w871141)
variable {n : ℕ} (L : w148367 n) (S : Submodule ℂ (w295602 n ℂ))

abbrev w059037 (a b : w295602 n ℂ) : w295602 n ℂ := ad L ℂ a *ᵥ b
abbrev v027078 (a b : w295602 n ℂ) : ℂ := a ⬝ᵥ w825663 L ℂ *ᵥ b
structure w496833 : Prop where
  sub : ∀ a ∈ S, ∀ b ∈ S, w059037 L a b ∈ S
  w443008 : ∀ x, (∀ a ∈ S, w059037 L a x = 0) → ∀ a ∈ S, v027078 L x a = 0
  inv : ∃ c : w295602 n ℂ → w295602 n ℂ, (∀ a b, c (w059037 L a (c b)) = w059037 L (c a) b) ∧ (∀ a ∈ S, c a ∈ S) ∧ ∀ a, v027078 L a (c a) = 0 → a = 0
structure w609625 (e : w427199 n ℂ) : Prop where
  id : e * e = e
  w537118 : ∀ a b, v027078 L (e *ᵥ a) b = v027078 L a (e *ᵥ b)
  ne : e ≠ 0
  le : ∀ a, e *ᵥ a ∈ S
  w001567 : ∀ a ∈ S, ∀ b, e *ᵥ b = b → e *ᵥ w059037 L a b = w059037 L a b
  min : ∀ W : Submodule ℂ (w295602 n ℂ), (∀ a ∈ S, ∀ b ∈ W, e *ᵥ b = b → w059037 L a b ∈ W) → ∀ x ∈ W, e *ᵥ x = x → x ≠ 0 → ∀ b, e *ᵥ b ∈ W
variable {L S} {e e' ω : w427199 n ℂ} {a b x : w295602 n ℂ}
theorem w182101 (a b x : w295602 n ℂ) : v027078 L (w059037 L a b) x = v027078 L a (w059037 L b x) := by
  rw [v027078, w059037, w605519, neg_dotProduct, w519622, neg_neg]
theorem w486892 : eᵀ * w825663 L ℂ = w825663 L ℂ * e' ↔ ∀ a b, v027078 L (e *ᵥ a) b = v027078 L a (e' *ᵥ b) := by
  simp only [v027078, ← vecMul_transpose e, ← dotProduct_mulVec, mulVec_mulVec]
  exact ⟨fun h _ _ => by rw [h], w307637⟩
theorem w333131 (i : e * e = e) (s : ∀ a b, v027078 L (e *ᵥ a) b = v027078 L a (e *ᵥ b)) : Minimal (fun V : Submodule ℂ _ =>
    V ≠ ⊥ ∧ V ≤ S ∧ ∀ a ∈ S, ∀ b ∈ V, w059037 L a b ∈ V) (LinearMap.range e.mulVecLin) ↔ w609625 L S e := by
  have m : ∀ b, b ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ b = b := fun b =>
    ⟨fun ⟨c, h⟩ => by rw [← h, mulVecLin_apply, mulVec_mulVec, i], fun h => ⟨b, h⟩⟩
  refine ⟨fun h => ⟨i, s, fun z => h.1.1 (by simp [z]), fun a => h.1.2.1 ⟨a, rfl⟩, fun a u b v => (m _).1 (h.1.2.2 a u b ((m b).2 v)),
    fun W w x u v d b => (h.2 (y := W ⊓ LinearMap.range e.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨x, ⟨u, x, v⟩, d⟩, inf_le_right.trans h.1.2.1, fun a u b v =>
      ⟨w a u b v.1 ((m b).1 v.2), h.1.2.2 a u b v.2⟩⟩ inf_le_right ⟨b, rfl⟩).1⟩, fun h => ⟨⟨fun z => h.ne (ext_iff_mulVec.2 fun v =>
    (z.le ⟨v, rfl⟩).trans (zero_mulVec v).symm), fun _ ⟨a, u⟩ => u ▸ h.le a, fun a u b v => (m _).2 (h.w001567 a u b ((m b).1 v))⟩,
    fun W w l _ ⟨b, u⟩ => ?_⟩⟩
  obtain ⟨x, v, d⟩ := (Submodule.ne_bot_iff _).1 w.1
  exact u ▸ h.min W (fun a u b v _ => w.2.2 a u b v) x v ((m x).1 (l v)) d b
namespace w496833
variable (s : w496833 L S)
include s
theorem v253188 (h : ∀ b, v027078 L a b = 0) : a = 0 := s.inv.elim fun _ c => c.2.2 a (h _)
theorem w258507 (u : a ∈ S) (h : ∀ b ∈ S, v027078 L a b = 0) : a = 0 := s.inv.elim fun _ c => c.2.2 a (h _ (c.2.1 a u))
theorem ext (h : ∀ x, v027078 L a x = v027078 L b x) : a = b := sub_eq_zero.1 (s.v253188 fun x => (sub_dotProduct _ _ _).trans (sub_eq_zero.2 (h x)))
theorem w837394 {I : Submodule ℂ (w295602 n ℂ)} (l : I ≤ S) (i : ∀ a ∈ S, ∀ b ∈ I, w059037 L a b ∈ I) :
    ∀ w ∈ I, (∀ x ∈ I, v027078 L w x = 0) → w = 0 := by
  obtain ⟨c, c1, c2, w915672⟩ := s.inv
  refine fun w u k => s.w258507 (l u) (s.w443008 w fun a v => w915672 _ ?_)
  have := i a v w u
  rw [w182101, w915672 (w059037 L w (c (w059037 L a w))) (by rw [c1, w182101]; exact k _ (i _ (c2 _ (l this)) _ (i _ (c2 w (l u)) _ this))), v027078,
    mulVec_zero, dotProduct_zero]
end w496833
namespace w609625
variable (h : w609625 L S e)
include h
theorem w221971 (a : w295602 n ℂ) : e *ᵥ e *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, h.id]
theorem ex : ∃ x, e *ᵥ x = x ∧ x ≠ 0 := (not_forall.1 fun z => h.ne (ext_iff_mulVec.2 z)).elim fun v z =>
  ⟨e *ᵥ v, h.w221971 v, zero_mulVec v ▸ z⟩
theorem w847524 (T : w427199 n ℂ) (t : ∀ b, e *ᵥ b = b → e *ᵥ T *ᵥ b = T *ᵥ b ∧ ∀ a ∈ S, T *ᵥ w059037 L a b = w059037 L a (T *ᵥ b)) :
    ∃ z : ℂ, T * e = z • e := by
  obtain ⟨x, x1, w838305⟩ := h.ex
  let H := LinearMap.eqLocus e.mulVecLin LinearMap.id
  haveI : Nontrivial H := ⟨⟨x, x1⟩, 0, fun u => w838305 (congrArg Subtype.val u)⟩
  obtain ⟨z, v, u⟩ := (Module.End.exists_eigenvalue (T.mulVecLin.restrict (p := H) (q := H) fun b u => (t b u).1)).imp
    fun _ => Module.End.HasEigenvalue.exists_hasEigenvector
  refine ⟨z, ext_iff_mulVec.2 fun b => ?_⟩
  rw [← mulVec_mulVec, smul_mulVec]
  have m : ∀ b, b ∈ Module.End.eigenspace T.mulVecLin z ↔ T *ᵥ b = z • b := fun _ => Module.End.mem_eigenspace_iff
  exact (m _).1 (h.min _ (fun a u b v w => (m _).2 (((t b w).2 a u).trans ((congrArg _ ((m b).1 v)).trans (mulVec_smul _ _ _))))
    v.1 ((m _).2 (congrArg Subtype.val u.apply_eq_smul)) v.2 (fun d => u.2 (Subtype.ext d)) b)
variable (s : w496833 L S)
include s
theorem v253188 (u : e *ᵥ a = a) (k : ∀ b, e *ᵥ b = b → v027078 L a b = 0) : a = 0 := s.v253188 fun b => by rw [← u, h.w537118, k _ (h.w221971 b)]
theorem v089970 (N : ∀ b ∈ S, w059037 L a b ∈ S) (u : e *ᵥ b = b) : w059037 L a b = w059037 L (e *ᵥ a) b :=
  sub_eq_zero.1 (s.w258507 (sub_mem (N b (u ▸ h.le b)) (s.sub _ (h.le a) _ (u ▸ h.le b))) fun x v => (sub_dotProduct _ _ _).trans
    (sub_eq_zero.2 ((w182101 _ _ _).trans (Eq.symm ((w182101 _ _ _).trans (by
      rw [h.w537118, w059037, w605519 b, mulVec_neg, h.w001567 x v b u]))))))
theorem w831843 (N : ∀ b ∈ S, w059037 L a b ∈ S) (u : e *ᵥ b = b) : e *ᵥ w059037 L a b = w059037 L a b := by
  rw [h.v089970 s N u, h.w001567 _ (h.le a) b u]
theorem v473848 (N : ∀ b ∈ S, w059037 L a b ∈ S) (x : w295602 n ℂ) : e *ᵥ w059037 L a x = w059037 L a (e *ᵥ x) := s.ext fun b => by
  rw [← h.w831843 s N (h.w221971 x), h.w537118, h.w537118, v027078, v027078, w519622, w519622]
  exact congrArg Neg.neg ((congrArg (v027078 L x) (h.w831843 s N (h.w221971 b)).symm).trans (h.w537118 _ _).symm)
theorem hom (N : ∀ b ∈ S, w059037 L a b ∈ S) (x : w295602 n ℂ) : e *ᵥ w059037 L a x = w059037 L (e *ᵥ a) (e *ᵥ x) := by
  rw [h.v473848 s N, h.v089970 s N (h.w221971 x)]
theorem w382957 (u : e *ᵥ x = x) (k : ∀ b, e *ᵥ b = b → w059037 L b x = 0) : x = 0 :=
  s.w258507 (u ▸ h.le x) (s.w443008 x fun a v => (h.v089970 s (s.sub a v) u).trans (k _ (h.w221971 a)))
theorem w481399 (c : ω ∈ v325187 L ℂ) (o : ∀ a ∈ S, ω *ᵥ a ∈ S) : ∃ z : ℂ, ω * e = z • e ∧ e * ω = z • e := by
  have k : ∀ a b, ω *ᵥ w059037 L a b = w059037 L a (ω *ᵥ b) := fun a b => by rw [w059037, w059037, mulVec_mulVec, mulVec_mulVec, w327887.1 c]
  have l : ∀ b, e *ᵥ b = b → e *ᵥ ω *ᵥ b = ω *ᵥ b := fun b u => sub_eq_zero.1 (s.w258507 (sub_mem (h.le _) (o b (u ▸ h.le b)))
    (s.w443008 _ fun a v => by
      rw [w059037, mulVec_sub, sub_eq_zero]
      refine (h.v473848 s (s.sub a v) _).symm.trans ?_
      rw [w059037, mulVec_mulVec b, ← w327887.1 c, ← w112261 c, h.w001567 _ (o a v) b u]))
  obtain ⟨z, u⟩ := h.w847524 ω fun b u => ⟨l b u, fun a _ => k a b⟩
  refine ⟨z, u, ext_iff_mulVec.2 fun a => s.ext fun b => ?_⟩
  rw [← mulVec_mulVec, h.w537118, v027078, w650234 c, mulVec_mulVec b, u, smul_mulVec, smul_mulVec, mulVec_smul, dotProduct_smul, v027078,
    smul_dotProduct]
  exact congrArg _ (h.w537118 _ _).symm
theorem w775305 (h' : w609625 L S e') (d : e ≠ e') : e * e' = 0 := by
  have k : ∀ {e e'}, w609625 L S e → w609625 L S e' → ∀ x, e *ᵥ x = x → e' *ᵥ x = x → x ≠ 0 → ∀ b, e' *ᵥ e *ᵥ b = e *ᵥ b :=
    fun h h' x u v z => h.min (LinearMap.eqLocus (mulVecLin _) LinearMap.id) (fun a w b t _ => h'.w001567 a w b t) x v u z
  refine ext_iff_mulVec.2 fun a => (mulVec_mulVec _ _ _).symm.trans ((h.w382957 s (h.w221971 _) fun b u => by_contra fun z => d
    (ext_iff_mulVec.2 fun v => s.ext fun w => ?_)).trans (zero_mulVec a).symm)
  have u1 := h.w001567 _ (h'.le a) b u
  rw [w059037, w605519, neg_eq_zero, ← w059037, ← h.v089970 s (s.sub _ (h'.le a)) u] at z
  have w780697 : e' *ᵥ w059037 L (e' *ᵥ a) b = w059037 L (e' *ᵥ a) b := by
    rw [w059037, w605519, mulVec_neg, h'.w001567 b (u ▸ h.le b) _ (h'.w221971 a)]
  rw [← k h h' _ u1 w780697 z, h'.w537118, h.w537118, k h' h _ w780697 u1 z, h'.w537118]
end w609625
theorem proj {M : Submodule ℂ (w295602 n ℂ)} (h : ∀ w ∈ M, (∀ x ∈ M, v027078 L w x = 0) → w = 0) :
    ∃ e : w427199 n ℂ, e * e = e ∧ (∀ a b, v027078 L (e *ᵥ a) b = v027078 L a (e *ᵥ b)) ∧ LinearMap.range e.mulVecLin = M := by
  choose f f1 f2 using w582146 M h
  simp only [sub_dotProduct, sub_eq_zero] at f2
  have u : ∀ z, ∀ v ∈ M, (∀ x ∈ M, v027078 L z x = v027078 L v x) → f z = v := fun z v m k => sub_eq_zero.1 (h _ (sub_mem (f1 z) m)
    fun x w => (sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((f2 z x w).symm.trans (k x w))))
  have l : IsLinearMap ℂ f := ⟨fun a b => u _ _ (add_mem (f1 a) (f1 b)) fun x w => by simp only [add_dotProduct, ← f2 _ x w],
    fun c a => u _ _ (M.smul_mem c (f1 a)) fun x w => by simp only [smul_dotProduct, ← f2 _ x w]⟩
  have e : ∀ z, LinearMap.toMatrix' (l.mk' f) *ᵥ z = f z := LinearMap.toMatrix'_mulVec _
  refine ⟨LinearMap.toMatrix' (l.mk' f), ext_iff_mulVec.2 fun z => by rw [← mulVec_mulVec, e, e, u _ _ (f1 z) fun _ _ => rfl],
    fun a b => ?_, le_antisymm (fun _ ⟨z, w⟩ => ((e z).symm.trans w) ▸ f1 z) fun z w => ⟨z, (e z).trans (u _ _ w fun _ _ => rfl)⟩⟩
  rw [e, e, v027078, v027078, f2 a _ (f1 b), w198395, f2 b _ (f1 a), w198395]
theorem w496833.v989340 (s : w496833 L S) : ∃ T : Finset (w427199 n ℂ), T.card ≤ n ∧ (∀ e, e ∈ T ↔ w609625 L S e) ∧ ∀ a ∈ S, ∑ e ∈ T, e *ᵥ a = a := by
  choose x x1 w838305 using fun e : {e | w609625 L S e} => e.2.ex
  have li : LinearIndependent ℂ x := linearIndependent_iff'.2 fun t g z i u => by
    have := congrArg i.1.mulVecLin z
    rw [map_sum, Finset.sum_eq_single_of_mem i u fun j _ d => by rw [map_smul, mulVecLin_apply, ← x1, mulVec_mulVec,
      i.2.w775305 s j.2 (Subtype.coe_ne_coe.2 d.symm), zero_mulVec, smul_zero], map_smul, mulVecLin_apply, x1, map_zero] at this
    exact (smul_eq_zero.1 this).resolve_right (w838305 i)
  haveI := li.finite
  haveI := Fintype.ofFinite {e | w609625 L S e}
  have mt : ∀ e, e ∈ {e | w609625 L S e}.toFinset ↔ w609625 L S e := fun _ => Set.mem_toFinset
  refine ⟨{e | w609625 L S e}.toFinset, (Set.toFinset_card _).trans_le (li.fintype_card_le_finrank.trans_eq (by simp)),
    mt, fun a u => sub_eq_zero.1 (by_contra fun z => ?_)⟩
  obtain ⟨M, l, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V : Submodule ℂ _ => V ≠ ⊥ ∧ V ≤ S ∧ ∀ a ∈ S, ∀ b ∈ V, w059037 L a b ∈ V)
    (S ⊓ ⨅ e : {e | w609625 L S e}, LinearMap.ker e.1.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨_, ⟨sub_mem (sum_mem fun e v =>
      ((mt e).1 v).le a) u, (Submodule.mem_iInf _).2 fun e => by
        rw [LinearMap.mem_ker, map_sub, map_sum, Finset.sum_eq_single_of_mem e.1 (Set.mem_toFinset.2 e.2) fun j v d => by
          rw [mulVecLin_apply, mulVec_mulVec, e.2.w775305 s ((mt j).1 v) d.symm, zero_mulVec]]
        exact sub_eq_zero.2 (e.2.w221971 a)⟩, z⟩, inf_le_left, fun a u b v => ⟨s.sub a u b v.1, (Submodule.mem_iInf _).2 fun e =>
      (e.2.v473848 s (s.sub a u) b).trans ((congrArg _ ((Submodule.mem_iInf _).1 v.2 e)).trans (mulVec_zero _))⟩⟩
  obtain ⟨e, e1, e2, rfl⟩ := proj (s.w837394 m.1.2.1 m.1.2.2)
  have f := (w333131 e1 e2).1 m
  exact w838305 ⟨e, f⟩ ((x1 _).symm.trans ((Submodule.mem_iInf _).1 (l ⟨_, x1 ⟨e, f⟩⟩).2 ⟨e, f⟩))

section
variable (σ : ℂ ≃+* ℂ)
theorem w768982 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : w295602 n ℂ) : σ ∘ (A *ᵥ x) = A.map σ *ᵥ σ ∘ x :=
  funext fun i => (σ : ℂ →+* ℂ).map_mulVec A x i
theorem w420481 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : (w871141 A).map σ = w871141 A := Matrix.ext fun _ _ => map_ratCast σ _
theorem w560509 {P : w295602 n ℂ → Prop} (h : ∀ x, P (σ ∘ x)) (x : w295602 n ℂ) : P x := w487923 σ x ▸ h _
theorem w949143 (a b : w295602 n ℂ) : v027078 L (σ ∘ a) (σ ∘ b) = σ (v027078 L a b) := by simp [w825663, mulVec, dotProduct]
theorem w400170 {W : w508236 n} (h : x ∈ v015092 W) : σ ∘ x ∈ v015092 W :=
  w101330.2 fun φ => w101330.1 h (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
theorem w609625.map (h : w609625 L S e) (c : ∀ τ : ℂ ≃+* ℂ, ∀ a ∈ S, τ ∘ a ∈ S) : w609625 L S (e.map σ) :=
  have i : ∀ {a b : w295602 n ℂ}, σ ∘ a = σ ∘ b → a = b := fun u => σ.injective.comp_left u
  have c' : ∀ a, σ ∘ a ∈ S → a ∈ S := fun a u => w487923 σ.symm a ▸ c σ.symm _ u
  ⟨(Matrix.map_mul (f := σ)).symm.trans (congrArg (·.map σ) h.id), w560509 σ fun a => w560509 σ fun b => by
    rw [← w768982, ← w768982, w949143, w949143, h.w537118], fun z => h.ne (Matrix.ext fun i j => σ.map_eq_zero_iff.1 (congrFun₂ z i j)),
    w560509 σ fun a => w768982 σ e a ▸ c σ _ (h.le a), w560509 σ fun a u => w560509 σ fun b v => by
      rw [w059037, ← w275882, ← w768982, h.w001567 a (c' a u) b (i ((w768982 σ e b).trans v))],
    fun W w => w560509 σ fun x u v d => w560509 σ fun b => w768982 σ e b ▸ h.min (W.comap (⟨⟨(σ ∘ ·), fun _ _ => funext fun _ =>
      map_add σ _ _⟩, w988095 σ⟩ : w295602 n ℂ →ₛₗ[(σ : ℂ →+* ℂ)] w295602 n ℂ)) (fun a u b v t => show σ ∘ _ ∈ W from Set.mem_of_eq_of_mem (w275882 σ a b)
        (w _ (c σ a u) _ v ((w768982 σ e b).symm.trans (congrArg _ t)))) x u (i ((w768982 σ e x).trans v))
          (fun z => d (by rw [z]; exact funext fun _ => map_zero σ)) b⟩
end

theorem w121806 {W : w508236 n} : v015092 W ≤ S ↔ ∀ a ∈ W, w512442 n a ∈ S :=
  Submodule.span_le.trans (Set.image_subset_iff.trans (forall₂_congr fun a _ => by rw [w962482]; rfl))
theorem w451526 {W : w508236 n} {a : w295602 n ℚ} (h : a ∈ W) : w512442 n a ∈ v015092 W := w121806.1 le_rfl a h
theorem w342161 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (a : w295602 n ℚ) : w871141 A *ᵥ w512442 n a = w512442 m (A *ᵥ a) :=
  funext fun i => ((Rat.castHom ℂ).map_mulVec A a i).symm
theorem w210872 {m : ℕ} {W : w508236 n} {A : Matrix (Fin m) (Fin n) ℂ} {V : Submodule ℂ (w295602 m ℂ)} (h : ∀ a ∈ W, A *ᵥ w512442 n a ∈ V) :
    ∀ a ∈ v015092 W, A *ᵥ a ∈ V := (w121806 (S := V.comap A.mulVecLin)).2 h
theorem w267521 {W : w508236 n} (h : ∀ a ∈ W, w059037 L (w512442 n a) b ∈ S) : ∀ a ∈ v015092 W, w059037 L a b ∈ S := fun a u => by
  rw [w059037, w605519]
  exact neg_mem (w210872 (fun a v => by rw [w605519]; exact neg_mem (h a v)) a u)
theorem w190160 {V W W' : w508236 n} (h : ∀ a ∈ V, ∀ b ∈ W, ad L ℚ a *ᵥ b ∈ W') : ∀ a ∈ v015092 V, ∀ b ∈ v015092 W, w059037 L a b ∈ v015092 W' :=
  fun a u b v => w267521 (fun a u => w210872 (fun b v => w894268 a b ▸ w451526 (h a u b v)) b v) a u
theorem w318149 {W : w508236 n} {y : w295602 n ℝ} (h : y ∈ w398963 W) : v337716 y ∈ v015092 W :=
  w101330.2 fun φ => w990276.1 h (φ.comp (ofRealCLM.toLinearMap.restrictScalars ℚ))
variable {D D' : w063846} {U W : w508236 D.n} {y : w295602 D.n ℝ}
open scoped ComplexOrder in
theorem w082310 (h : D.w496948 W y) (d : W ≤ D.w107538 W) : w496833 D.L (v015092 W) := by
  have p := v286093.w409743 h.1
  have t : w178655 D.L (v337716 y) = (w178655 D.L y).map ofReal := by
    rw [w178655, w178655, w108612]
    ext i j
    simp [sq, mul_apply, one_apply, apply_ite ofReal]
  have u : ∀ a, starRingAut ∘ (w178655 D.L (v337716 y) *ᵥ a) = w178655 D.L (v337716 y) *ᵥ starRingAut ∘ a := fun a => by
    rw [w768982, t]
    exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => conj_ofReal _)
  refine ⟨w190160 h.2.1, fun x k => (w121806 (S := LinearMap.ker (toBilin' (w825663 D.L ℂ) x))).2 ?_ |>.trans' le_rfl |> fun l a m =>
    (toBilin'_apply' _ _ _).symm.trans (l m), fun a => w178655 D.L (v337716 y) *ᵥ starRingAut ∘ a, fun a b => ?_,
    fun a m => w210872 (fun b v => ?_) _ (w400170 _ m), fun a k => by_contra fun z => ?_⟩
  · refine fun a m => (Submodule.span_le (p := ((LinearMap.ker (toBilin' (w825663 D.L ℂ) x)).restrictScalars ℚ).comap (w512442 D.n))).2 ?_ (d m)
    rintro _ ⟨a, u, b, -, rfl⟩
    refine (toBilin'_apply' _ _ _).trans ?_
    rw [w894268, ← neg_eq_zero, ← w519622, show _ *ᵥ x = 0 from k _ (w451526 u), zero_dotProduct]
  · beta_reduce
    rw [w059037, w275882, u, (w582246 (w178239 p)).w059037, mulVec_mulVec _ (w178655 D.L (v337716 y)), w310680 (w178239 p), one_mulVec]
    exact congrArg _ (star_star b)
  · rw [t, w962482, ← w801708]
    exact w318149 (v286093.w443828 h (w663332 v))
  · refine ((w444814 p.2).dotProduct_mulVec_pos (star_ne_zero.2 z)).ne' ?_
    rw [star_star, ← neg_zero, ← k, v027078, mulVec_mulVec, t, w325980, ← dotProduct_neg, ← neg_mulVec]
    exact congrArg (a ⬝ᵥ · *ᵥ _) (Matrix.ext fun i j => by simp [w178655, mul_apply])
theorem w887058 {e : w427199 D.n ℂ} : w107230 D U e ↔ w609625 D.L (v015092 (v657442 D U)) e := by
  have : (fun V : Submodule ℂ _ => V ≠ ⊥ ∧ V ≤ v015092 (v657442 D U) ∧ ∀ a ∈ v657442 D U, ∀ b ∈ V, w871141 (ad D.L ℚ a) *ᵥ b ∈ V) =
      fun V => V ≠ ⊥ ∧ V ≤ v015092 (v657442 D U) ∧ ∀ a ∈ v015092 (v657442 D U), ∀ b ∈ V, w059037 D.L a b ∈ V := funext fun V => propext
    (and_congr_right' (and_congr_right' ⟨fun h a u b v => w267521 (fun a u => by rw [w059037, w953561]; exact h a u b v) a u,
      fun h a u b v => by have := h _ (w451526 u) b v; rwa [w059037, w953561] at this⟩))
  rw [w107230, this, w486892]
  exact ⟨fun h => (w333131 h.1 h.2.1).1 h.2.2, fun h => ⟨h.id, h.w537118, (w333131 h.id h.w537118).2 h⟩⟩
theorem w225901 {V : w508236 D.n} : v657442 D U ≤ V ↔ ∀ ω ∈ v325187 D.L ℚ, ∀ a ∈ U, ω *ᵥ a ∈ V :=
  Submodule.span_le.trans ⟨fun h ω u a v => h ⟨ω, w327887.1 u, a, v, rfl⟩, fun h _ ⟨ω, u, a, v, e⟩ => e ▸ h ω (w327887.2 u) a v⟩
theorem w510716 : U ≤ v657442 D U := fun a u => one_mulVec a ▸ w225901.1 le_rfl 1 (one_mem _) a u
theorem w910639 {ω : w427199 D.n ℚ} (h : ω ∈ v325187 D.L ℚ) : ∀ a ∈ v657442 D U, ω *ᵥ a ∈ v657442 D U :=
  (w225901 (V := (v657442 D U).comap ω.mulVecLin)).2 fun ω' u a v => show ω *ᵥ _ ∈ v657442 D U from Set.mem_of_eq_of_mem (mulVec_mulVec _ _ _)
    (w225901.1 le_rfl _ (mul_mem h u) a v)
theorem w947396 {a : w295602 D.n ℚ} (h : ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ v657442 D W) : ∀ b ∈ v657442 D U, ad D.L ℚ a *ᵥ b ∈ v657442 D W :=
  (w225901 (V := (v657442 D W).comap (ad D.L ℚ a).mulVecLin)).2 fun ω u b v => show ad D.L ℚ a *ᵥ ω *ᵥ b ∈ v657442 D W from Set.mem_of_eq_of_mem (by
    rw [mulVec_mulVec, ← w327887.1 u, mulVec_mulVec]) (w910639 u _ (h b v))
theorem w842896 : D.w496948 U y ↔ y ∈ D.X ∧ D.Sub U ∧ ∀ φ : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ U, ad D.L ℚ (φ ∘ y) *ᵥ x ∈ U := by
  simp only [w063846.w496948, w990276, w194913]
  exact and_congr_right' (and_congr_right' ⟨fun h φ x u => h x u φ, fun h x u φ => h φ x u⟩)
theorem w345817 (h : D.w496948 U y) : D.w496948 (v657442 D U) y := w842896.2 ⟨h.1, fun a u => w947396 fun b v => by
  rw [w605519]
  exact neg_mem (w947396 (fun a u => w510716 (h.2.1 b v a u)) a u), fun φ => w947396 fun b v => w510716 ((w842896.1 h).2.2 φ b v)⟩
theorem w232856 (h : D.v970510 U y) : D.v970510 (v657442 D U) y := by
  refine ⟨w345817 h.1, fun V s l => w225901.2 fun ω u a v => (Submodule.mem_iInf _).1 (h.2 (⨅ ω : v325187 D.L ℚ, V.comap ω.1.mulVecLin) (fun a u b v =>
      (Submodule.mem_iInf _).2 fun ω => ?_) (fun w m => w990276.2 fun φ => (Submodule.mem_iInf _).2 fun ω =>
        w990276.1 (w034229.2 (l ⟨?_, ?_⟩)) φ) v) ⟨ω, u⟩⟩
  · rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, ← w112261 ω.2, ← one_mulVec b]
    exact s _ ((Submodule.mem_iInf _).1 u ω) _ ((Submodule.mem_iInf _).1 v 1)
  · exact w034229.1 (w156905.2 (w225901.1 le_rfl _ ω.2) m.1)
  · obtain ⟨z, rfl⟩ := m.2
    exact ⟨w343542 ω.1 *ᵥ z, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ z) (w327887.1 (w413334 ω.2) y).symm).trans (mulVec_mulVec _ _ _).symm)⟩
theorem w569572 (w485162 : F.w814132) (h : D.v970510 U y) : w496833 D.L (v015092 (v657442 D U)) :=
  w082310 (w232856 h).1 ((w485162 D _ y).2 (w232856 h)).2.1.ge
theorem w302763 {ω : w427199 D.n ℚ} (h : ω ∈ v325187 D.L ℚ) : ∀ a ∈ v015092 (v657442 D U), w871141 ω *ᵥ a ∈ v015092 (v657442 D U) :=
  w210872 fun a u => w342161 ω a ▸ w451526 (w910639 h a u)
theorem w609625.w069986 {e : w427199 D.n ℂ} (h : w609625 D.L (v015092 (v657442 D U)) e) (s : w496833 D.L (v015092 (v657442 D U))) (b : w295602 D.n ℂ) :
    ∃ a ∈ v015092 U, e *ᵥ a = e *ᵥ b := by
  refine h.w221971 b ▸ w210872 (V := (v015092 U).map e.mulVecLin) ((w225901 (V := ((((v015092 U).map e.mulVecLin).comap e.mulVecLin).restrictScalars
    ℚ).comap (w512442 D.n))).2 fun ω u a v => ?_) _ (h.le b)
  obtain ⟨z, -, w⟩ := h.w481399 s (ω := w871141 ω) (w413334 u) (w302763 u)
  exact ⟨z • w512442 D.n a, Submodule.smul_mem _ _ (w451526 v), show e *ᵥ _ = e *ᵥ _ by
    rw [← w342161, mulVec_mulVec, w, smul_mulVec, mulVec_smul]⟩
theorem w392876 (w485162 : F.w814132) {U' : w508236 D'.n} {y' β e e'} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ} (h : D.v970510 U y) (h' : D'.v970510 U' y')
    (t : v033979 ψ U U' β e e') (q : ℕ) : ∃ N, w599269 ψ q N := by
  obtain ⟨T, -, a1, -⟩ := (w569572 w485162 h).v989340
  obtain ⟨T', -, a2, -⟩ := (w569572 w485162 h').v989340
  have fin : (⋃ e ∈ T, ⋃ e' ∈ T', {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ | ψ * e = ψ ∧
      ∀ a ∈ v015092 U, ψ *ᵥ a = e' *ᵥ w871141 β *ᵥ a}).Finite :=
    T.finite_toSet.biUnion fun e u => T'.finite_toSet.biUnion fun e' _ => Set.Subsingleton.finite fun ψ v ψ' w =>
      ext_iff_mulVec.2 fun b => by
        obtain ⟨a, m, k⟩ := ((a1 e).1 u).w069986 (w569572 w485162 h) b
        rw [← v.1, ← w.1, ← mulVec_mulVec, ← mulVec_mulVec, ← k, mulVec_mulVec, mulVec_mulVec, v.1, w.1, v.2 a m, w.2 a m]
  have al : ∀ p : Fin D'.n × Fin D.n, ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ (d • ψ p.1 p.2) := fun p => by
    refine ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (isIntegral_trans (A := (⊥ : IntermediateField ℚ ℂ)) _ (IsAlgebraic.isIntegral
      ((w810138.F.w774639 w810138.F.w094303 (⊥ : IntermediateField ℚ ℂ).toSubfield (IntermediateField.botEquiv ℚ ℂ).injective.countable).2.1 _
        ((fin.image fun ψ => ψ p.1 p.2).countable.mono ?_)))).isAlgebraic).exists_integral_multiple
    rintro _ ⟨σ, -, rfl⟩
    refine ⟨ψ.map σ, Set.mem_biUnion ((a1 _).2 ((w887058.1 t.fac.1).map σ fun τ _ => w400170 τ)) (Set.mem_biUnion ((a2 _).2
      ((w887058.1 t.fac.2).map σ fun τ _ => w400170 τ)) ⟨(Matrix.map_mul (f := σ)).symm.trans (congrArg (·.map σ) t.psi.1),
        w560509 σ fun a m => ?_⟩), rfl⟩
    rw [← w420481 σ, ← w768982, ← w768982, ← w768982, t.psi.2 a (w487923 σ.symm a ▸ w400170 σ.symm m)]
  choose d d0 d1 using al
  refine ⟨(∏ p, d p).natAbs, Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => d0 p), 0, fun i j => ?_⟩
  obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem d (Finset.mem_univ (i, j)))
  have := (d1 (i, j)).smul c
  rw [smul_smul, mul_comm, ← hc] at this
  simpa using this

end w581521.w209888.R

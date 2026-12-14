module

public import P.M81702
public import P.M69452

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u
open v747052 v747052.Sub

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem v747052.Sub.w602357 {M : v747052.{u} R} {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.w668941 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr v089462 (v205885.trans ?_)
  rw [w216599 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact v089462

namespace v747052.v556251
variable {M : v747052.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : v747052.v556251 𝒲)
include c
theorem v857113 (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
theorem v027533 {U : M.Sub Unit} (h : U ∈ 𝒲 Unit) : U.pow ι ∈ 𝒲 ι := by
  rw [v795506]
  exact Finset.inf_induction (c.v857113 ι) c.inf fun _ _ => c.comap _ _ h
end v747052.v556251

namespace w322504
variable {M : w322504.{u} R} {𝒲 w611393 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

namespace Indep
variable (h : M.Indep 𝒲 w611393) (c : v747052.v556251 𝒲) (c' : v747052.v556251 w611393)
include h c c'
theorem w811358 {S S' : M.Sub ι} (hS : S ∈ 𝒲 ι) (hS' : S' ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ w611393 Unit) :
    (S ⊔ S') ⊓ U.pow ι = S ⊓ U.pow ι ⊔ S' ⊓ U.pow ι := by
  refine (w481802 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).symm
  have h₁ := w863387 (S ⊓ U.pow ι) (S' ⊓ U.pow ι)
  rw [← inf_inf_distrib_right, h.w246876 c c' hS hU, h.w246876 c c' hS' hU,
    h.w246876 c c' (c.inf _ hS _ hS') hU] at h₁
  rw [h.w246876 c c' (c.sup _ hS _ hS') hU, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (w863387 S S')]
  exact le_of_eq (by ring)
theorem w639178 (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ w611393 Unit) :
    S.map t ⊓ U.pow κ = (S ⊓ U.pow ι).map t := by
  refine (w481802 (le_inf (v146988 t inf_le_left) ((v146988 t inf_le_right).trans (w458927 t U)))
    ?_).symm
  have h₁ := w361357 t (S ⊓ U.pow ι)
  rw [inf_right_comm, h.w246876 c c' hS hU,
    h.w246876 c c' (c.inf _ hS _ (c.comap t _ (c.bot κ))) hU, w361357 t S] at h₁
  rw [h.w246876 c c' (c.map t _ hS) hU]
  linarith
end Indep

theorem w826736 (t : Matrix κ ι R) (B : M.Sub κ) : w553964 (M := M) (B.v663963 t) =
    w553964 (M := M) ((⊤ : M.Sub ι).map t ⊓ B) + (w553964 (⊤ : M.Sub ι) - w553964 (M := M) ((⊤ : M.Sub ι).map t)) := by
  rw [w361357 t (B.v663963 t), v116500, inf_eq_right.2 (v698166 t bot_le), w361357 t ⊤, top_inf_eq]
  ring

namespace w392143
variable (C : M.w392143)

def w326279 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.w779923.Sub ι) :=
  {X | ∃ S : Fin C.n → M.Sub ι, (∀ j, S j ∈ 𝒲 ι) ∧ X = C.v205952 S}
def w554327 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.w779923.Sub ι) :=
  {X | ∃ S ∈ 𝒲 ι, X = C.w911254 ι S}

variable {C}
theorem w207952 (c : v747052.v556251 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) (j : Fin C.n) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) :
    C.v382616 j S ∈ 𝒲 ι := c.sup _ (c.inf _ hS _ (c.v027533 (hC _))) _ (c.v027533 (hC _))

theorem w861760 (c : v747052.v556251 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) : v747052.v556251 (C.w326279 𝒲) where
  bot ι _ := ⟨fun _ => ⊥, fun _ => c.bot ι, (C.w061100 fun _ => bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.inf _ (w207952 c hC j (hS j)) _ (w207952 c hC j (hS' j)), C.v519519 S S'⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.sup _ (w207952 c hC j (hS j)) _ (w207952 c hC j (hS' j)), C.v359667 S S'⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.map t _ (c.inf _ (hS j) _ (c.v027533 (hC _))), C.w263249 t S⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.comap t _ (w207952 c hC j (hS j)), C.w613775 t S⟩

theorem w017026 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.v382616 j S).w668941 (C.v382616 j T) = (C.v382616 j S).w668941 T ⊔ C.low (ι × κ) j := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨h₁, h₂⟩ := w602357.1 hx
    choose y hy z hz e using fun i => v041526.1 (h₂ i)
    refine v041526.2 ⟨fun p => y p.1 p.2, w602357.2 ⟨fun k => ?_, fun i => (hy i).1⟩, fun p => z p.1 p.2,
      v998217.2 fun p => v998217.1 (hz p.1) p.2, funext fun p => congrFun (e p.1) p.2⟩
    have : (fun i => y i k) = (fun i => x (i, k)) - fun i => z i k :=
      funext fun i => eq_sub_of_add_eq (congrFun (e i) k)
    rw [this]
    exact Submodule.sub_mem _ (h₁ k) (C.w576138 j S (v998217.2 fun i => v998217.1 (hz i) k))
  · obtain ⟨h₁, h₂⟩ := w602357.1 hx
    exact w602357.2 ⟨h₁, fun i => (le_sup_left : _ ≤ C.v382616 j T)
      ⟨h₂ i, v998217.2 fun k => v998217.1 (C.w117285 j S (h₁ k)) i⟩⟩
  · exact w602357.2 ⟨fun k => C.w576138 j S (v998217.2 fun i => v998217.1 hx (i, k)),
      fun i => C.w576138 j T (v998217.2 fun k => v998217.1 hx (i, k))⟩

theorem w276433 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.v382616 j S).w668941 T ⊓ C.low (ι × κ) j = (C.low ι j).w668941 T := w998530 fun x => by
  simp only [v695908, w602357]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun k => v998217.2 fun i => v998217.1 h₂ (i, k), h₁.2⟩, fun ⟨h₁, h₂⟩ =>
    ⟨⟨fun k => C.w576138 j S (h₁ k), h₂⟩, v998217.2 fun p => v998217.1 (h₁ p.2) p.1⟩⟩

theorem w873319 (S : Fin C.n → M.Sub ι) (T : M.Sub κ) :
    (C.v205952 S).w668941 (C.w911254 κ T) = C.v205952 fun j => (C.v382616 j (S j)).w668941 T := C.w374412 fun x => by
  have e : ∀ j, C.v382616 j ((C.v382616 j (S j)).w668941 T) = (C.v382616 j (S j)).w668941 (C.v382616 j T) := fun j => by
    rw [w017026, v382616, inf_eq_left.2]
    exact fun y hy => v998217.2 fun p => v998217.1 (C.w117285 j _ ((w602357.1 hy).1 p.2)) p.1
  rw [w907942, w602357, v185704]
  simp only [e, w602357, forall_and]
  refine and_congr ?_ ?_ <;> rw [forall_comm]
  · exact forall_congr' fun k => C.v185704 (x := fun i => x (i, k))
  · exact forall_congr' fun i => C.v185704 (x := fun k => x (i, k))

variable (h : M.Indep 𝒲 w611393) (c : v747052.v556251 𝒲) (c' : v747052.v556251 w611393) (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include h c hC
theorem w820440 : C.w779923.Indep (C.w326279 𝒲) (C.w554327 w611393) := by
  rintro ι κ _ _ _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  rw [w873319, w689100, w689100, w611596, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w570403, w276433, inf_eq_left.2, h _ (w207952 c hC j (hS j)) _ hT, h _ (c.v027533 (hC _)) _ hT,
    sub_mul]
  exact fun y hy => v998217.2 fun p => v998217.1 (C.w117285 j _ ((w602357.1 hy).1 p.2)) p.1

include c'
theorem w917831 {S S' : M.Sub ι} (hS : S ∈ w611393 ι) (hS' : S' ∈ w611393 ι) :
    C.w911254 ι (S ⊔ S') = C.w911254 ι S ⊔ C.w911254 ι S' := by
  rw [w907942, w907942, w907942, v359667, ← w517017]
  congr 1
  funext j
  rw [v382616, v382616, v382616, Indep.w811358 h.symm c' c hS hS' (hC _), sup_sup_distrib_right]
theorem w217610 {S S' : M.Sub ι} (hS : S ∈ w611393 ι) (hS' : S' ∈ w611393 ι) :
    C.w911254 ι (S ⊓ S') = C.w911254 ι S ⊓ C.w911254 ι S' := by
  refine w481802 ((C.w911254 ι).monotone.map_inf_le S S') ?_
  have h₁ := w863387 (C.w911254 ι S) (C.w911254 ι S')
  rw [← w917831 h c c' hC hS hS', w611596, w611596, w611596, ← w863387 S S'] at h₁
  rw [w611596]
  linarith
theorem w379628 (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ w611393 ι) :
    C.w911254 κ (S.map t) = (C.w911254 ι S).map t := by
  rw [w907942, w907942, w263249]
  refine C.w841606 fun j => ?_
  rw [← Indep.w639178 h.symm c' c t hS (hC _), v382616, v382616, inf_assoc, inf_idem]
theorem w880572 (t : Matrix κ ι R) {S : M.Sub κ} (hS : S ∈ w611393 κ) :
    C.w911254 ι (S.v663963 t) = (C.w911254 κ S).v663963 t := by
  refine w481802 (C.w187784.le_comap t S) ?_
  rw [w826736, w611596, w826736, ← w619036, ← w379628 h c c' hC t (c'.v857113 ι),
    ← w217610 h c c' hC (c'.map t _ (c'.v857113 ι)) hS, w611596, w611596, w611596]

theorem w717206 : v747052.v556251 (C.w554327 w611393) where
  bot ι _ := ⟨⊥, c'.bot ι, C.w868912.symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.inf _ hS _ hS', (w217610 h c c' hC hS hS').symm⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.sup _ hS _ hS', (w917831 h c c' hC hS hS').symm⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.map t _ hS, (w379628 h c c' hC t hS).symm⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.comap t _ hS, (w880572 h c c' hC t hS).symm⟩

theorem w543681 (j : Fin C.n) {U V : M.Sub Unit} (hU : U ∈ 𝒲 Unit) (hV : V ∈ w611393 Unit) :
    C.v382616 j U ⊓ C.v382616 j V ≤ C.v382616 j (U ⊓ V) := by
  have h₁ : C.v382616 j U ⊓ C.v382616 j V ≤ C.v382616 j U ⊓ V ⊔ C.low Unit j := by
    refine (inf_le_inf_left _ (sup_le_sup_right inf_le_left _ : C.v382616 j V ≤ V ⊔ C.low Unit j)).trans ?_
    rw [inf_sup_assoc_of_le _ (C.w576138 j U)]
  have h₂ := h.w811358 c c' (c.inf _ hU _ (c.v027533 (ι := Unit) (hC j.castSucc)))
    (c.v027533 (ι := Unit) (hC j.succ)) hV
  rw [w972527 V] at h₂
  refine h₁.trans (sup_le ?_ le_sup_right)
  rw [v382616, h₂]
  exact sup_le_sup (inf_right_comm _ _ _).le inf_le_left

end w392143
end w322504
end w357961

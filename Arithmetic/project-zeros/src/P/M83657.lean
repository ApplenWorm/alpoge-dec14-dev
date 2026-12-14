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
  refine Submodule.mem_inf.trans (and_congr v089462 ?_)
  refine v205885.trans (v089462.trans ?_)
  refine forall_congr' fun i => iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_))
  refine (w830422 _ x (k, i)).trans ((Fintype.sum_eq_single (i, k) fun q hq => ?_).trans ?_)
  · have w713276 : (k, i) ≠ q.swap := fun e => hq (by rw [← Prod.swap_swap q, ← e]; rfl)
    simp [w713276]
  · simp
private theorem w867562 {M : v747052.{u} R} {S : M.Sub ι} {T : M.Sub κ} {U : M.Sub Unit}
    (h : S ≤ U.pow ι) : S.w668941 T ≤ U.pow (ι × κ) := fun _ hx =>
  v998217.2 fun p => v998217.1 (h ((w602357.1 hx).1 p.2)) p.1

namespace v747052.v556251
variable {M : v747052.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : v747052.v556251 𝒲)
include c
theorem v857113 (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix Unit ι R) ⊥ (c.bot Unit)
theorem v027533 {U : M.Sub Unit} (h : U ∈ 𝒲 Unit) : U.pow ι ∈ 𝒲 ι := by
  rw [v747052.Sub.v795506]
  exact Finset.inf_induction (c.v857113 ι) (fun A hA B hB => c.inf A hA B hB) fun i _ => c.comap _ U
      h
end v747052.v556251

namespace w322504
variable {M : w322504.{u} R} {𝒲 w611393 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

namespace Indep
variable (h : M.Indep 𝒲 w611393) (c : v747052.v556251 𝒲) (c' : v747052.v556251 w611393)
include h c c'
theorem w811358 {S S' : M.Sub ι} (hS : S ∈ 𝒲 ι) (hS' : S' ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ w611393 Unit) :
    (S ⊔ S') ⊓ U.pow ι = S ⊓ U.pow ι ⊔ S' ⊓ U.pow ι := by
  refine (w481802 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _
      le_sup_right)) ?_).symm
  have m := w863387 (S ⊓ U.pow ι) (S' ⊓ U.pow ι)
  rw [inf_inf_inf_comm, inf_idem] at m
  linear_combination h.w246876 c c' (c.sup S hS S' hS') hU - m - h.w246876 c c' hS hU -
    h.w246876 c c' hS' hU + h.w246876 c c' (c.inf S hS S' hS') hU + w553964 U * w863387 S S'
theorem w639178 (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ w611393 Unit) :
    S.map t ⊓ U.pow κ = (S ⊓ U.pow ι).map t := by
  refine (w481802 (le_inf (v146988 t inf_le_left)
    ((v146988 t inf_le_right).trans (w458927 t U))) ?_).symm
  have hK : S ⊓ v747052.Sub.v663963 t ⊥ ∈ 𝒲 ι := c.inf _ hS _ (c.comap t ⊥ (c.bot κ))
  have e := w361357 t (S ⊓ U.pow ι)
  rw [inf_right_comm] at e
  linear_combination h.w246876 c c' (c.map t S hS) hU + e - h.w246876 c c' hS hU +
    h.w246876 c c' hK hU - w553964 U * w361357 t S
end Indep
theorem w826736 (t : Matrix κ ι R) (B : M.Sub κ) : w553964 (M := M) (B.v663963 t) =
    w553964 (M := M) ((⊤ : M.Sub ι).map t ⊓ B) + (w553964 (⊤ : M.Sub ι) - w553964 (M := M) ((⊤ : M.Sub ι).map t))
             := by
  have e1 := w361357 t (B.v663963 t)
  have e2 := w361357 t (⊤ : M.Sub ι)
  rw [v747052.Sub.v116500, inf_eq_right.2 (v698166 t bot_le)] at e1
  rw [top_inf_eq] at e2
  linarith

namespace w392143
variable (C : M.w392143)

def w326279 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.w779923.Sub ι) :=
  {X | ∃ S : Fin C.n → M.Sub ι, (∀ j, S j ∈ 𝒲 ι) ∧ X = C.v205952 S}
def w554327 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.w779923.Sub ι) :=
  {X | ∃ S ∈ 𝒲 ι, X = C.w911254 ι S}

variable {C}
theorem w207952 (c : v747052.v556251 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) (j : Fin C.n) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) :
    C.v382616 j S ∈ 𝒲 ι :=
  c.sup _ (c.inf _ hS _ (c.v027533 (hC _))) _ (c.v027533 (hC _))

theorem w861760 (c : v747052.v556251 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) : v747052.v556251 (C.w326279 𝒲) where
  bot ι _ := ⟨fun _ => ⊥, fun _ => c.bot ι, (C.w061100 fun _ => bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.inf _ (w207952 c hC j (hS j)) _ (w207952 c hC j (hS' j)), C.v519519 S
        S'⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.sup _ (w207952 c hC j (hS j)) _ (w207952 c hC j (hS' j)), C.v359667 S
        S'⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.map t _ (c.inf _ (hS j) _ (c.v027533 (hC _))), C.w263249 t S⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.comap t _ (w207952 c hC j (hS j)), C.w613775 t S⟩
private theorem w888302 {j : Fin C.n} {Z : M.Sub ι} (h : Z ≤ C.up ι j) : C.v382616 j Z = Z ⊔ C.low ι j := by
  rw [v382616, inf_eq_left.2 h]
theorem w017026 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.v382616 j S).w668941 (C.v382616 j T) = (C.v382616 j S).w668941 T ⊔ C.low (ι × κ) j := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨hcol, w908846⟩ := w602357.1 hx
    choose a ha b hb e using fun i => Submodule.mem_sup.1 (w908846 i)
    refine Submodule.mem_sup.2 ⟨fun p => a p.1 p.2,
      w602357.2 ⟨fun k => ?_, fun i => (Submodule.mem_inf.1 (ha i)).1⟩, fun p => b p.1 p.2,
      v998217.2 fun p => v998217.1 (hb p.1) p.2, funext fun p => congrFun (e p.1) p.2⟩
    have hk : (fun i => a i k) = (fun i => x (i, k)) - fun i => b i k :=
      funext fun i => eq_sub_of_add_eq (congrFun (e i) k)
    exact hk ▸ sub_mem (hcol k) (C.w576138 j S (v998217.2 fun i => v998217.1 (hb i) k))
  · obtain ⟨hcol, w908846⟩ := w602357.1 hx
    have w974735 : x ∈ (C.up (ι × κ) j).1 := w867562 (C.w117285 j S) hx
    exact w602357.2 ⟨hcol, fun i => (le_sup_left : T ⊓ C.up κ j ≤ C.v382616 j T)
      (Submodule.mem_inf.2 ⟨w908846 i, v998217.2 fun k => v998217.1 w974735 (i, k)⟩)⟩
  · exact w602357.2 ⟨fun k => C.w576138 j S (v998217.2 fun i => v998217.1 hx (i, k)),
      fun i => C.w576138 j T (v998217.2 fun k => v998217.1 hx (i, k))⟩
theorem w276433 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.v382616 j S).w668941 T ⊓ C.low (ι × κ) j = (C.low ι j).w668941 T := by
  refine le_antisymm (fun x hx => ?_) (le_inf (fun x hx => ?_) (w867562 le_rfl))
  · obtain ⟨hx, hl⟩ := Submodule.mem_inf.1 hx
    exact w602357.2 ⟨fun k => v998217.2 fun i => v998217.1 hl (i, k), (w602357.1 hx).2⟩
  · obtain ⟨hcol, w908846⟩ := w602357.1 hx
    exact w602357.2 ⟨fun k => C.w576138 j S (hcol k), w908846⟩
theorem w873319 (S : Fin C.n → M.Sub ι) (T : M.Sub κ) :
    (C.v205952 S).w668941 (C.w911254 κ T) = C.v205952 fun j => (C.v382616 j (S j)).w668941 T := by
  have key : ∀ j, C.v382616 j ((C.v382616 j (S j)).w668941 T) = (C.v382616 j (S j)).w668941 (C.v382616 j T) := fun j
      => by
    rw [w888302 (w867562 (C.w117285 j _)), w017026]
  refine C.w374412 fun x => ?_
  rw [v185704, w602357, w907942]
  simp only [key, w602357]
  refine ⟨fun ⟨hc, hr⟩ j => ⟨fun k => (C.v185704 (x := fun i => x (i, k))).1 (hc k) j,
      fun i => (C.v185704 (S := fun _ => T) (x := fun k => x (i, k))).1 (hr i) j⟩, fun hx => ?_⟩
  exact ⟨fun k => (C.v185704 (x := fun i => x (i, k))).2 fun j => (hx j).1 k,
    fun i => (C.v185704 (S := fun _ => T) (x := fun k => x (i, k))).2 fun j => (hx j).2 i⟩
variable (h : M.Indep 𝒲 w611393) (c : v747052.v556251 𝒲) (c' : v747052.v556251 w611393) (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include h c hC
theorem w820440 : C.w779923.Indep (C.w326279 𝒲) (C.w554327 w611393) := by
  rintro ι κ _ _ _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  rw [w873319, w689100, w689100, C.w611596, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have m := w863387 ((C.v382616 j (S j)).w668941 T) (C.low (ι × κ) j)
  rw [w276433, h _ (w207952 c hC j (hS j)) _ hT, h _ (c.v027533 (hC _)) _ hT] at m
  rw [w888302 (w867562 (C.w117285 j _)), sub_mul]
  linarith
include c'
theorem w917831 {S S' : M.Sub ι} (hS : S ∈ w611393 ι) (hS' : S' ∈ w611393 ι) :
    C.w911254 ι (S ⊔ S') = C.w911254 ι S ⊔ C.w911254 ι S' := by
  rw [w907942, w907942, w907942, v359667]
  refine C.w841606 fun j => ?_
  rw [C.w258452 (le_sup_of_le_left (C.w576138 j S)) (sup_le (C.w117285 j S)
      (C.w117285 j S')),
    v382616, v382616, v382616, Indep.w811358 h.symm c' c hS hS' (hC _), sup_sup_sup_comm, sup_idem]
theorem w217610 {S S' : M.Sub ι} (hS : S ∈ w611393 ι) (hS' : S' ∈ w611393 ι) :
    C.w911254 ι (S ⊓ S') = C.w911254 ι S ⊓ C.w911254 ι S' := by
  refine w481802 ((C.w911254 ι).monotone.map_inf_le S S') ?_
  have m1 := w863387 (C.w911254 ι S) (C.w911254 ι S')
  rw [← w917831 h c c' hC hS hS', C.w611596, C.w611596, C.w611596] at m1
  rw [C.w611596]
  linarith [w863387 S S']
theorem w379628 (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ w611393 ι) :
    C.w911254 κ (S.map t) = (C.w911254 ι S).map t := by
  rw [w907942, w907942, w263249]
  refine C.w841606 fun j => ?_
  rw [v382616, v382616, ← Indep.w639178 h.symm c' c t hS (hC _), inf_assoc, inf_idem]
theorem w880572 (t : Matrix κ ι R) {S : M.Sub κ} (hS : S ∈ w611393 κ) :
    C.w911254 ι (S.v663963 t) = (C.w911254 κ S).v663963 t := by
  refine w481802 (C.w140951 t S) ?_
  have e2 : (⊤ : C.w779923.Sub ι).map t = C.w911254 κ ((⊤ : M.Sub ι).map t) := by
    rw [w379628 h c c' hC t (c'.v857113 ι), C.w619036]
  have e1 : (⊤ : C.w779923.Sub ι).map t ⊓ C.w911254 κ S = C.w911254 κ ((⊤ : M.Sub ι).map t ⊓ S) := by
    rw [e2, w217610 h c c' hC (c'.map t ⊤ (c'.v857113 ι)) hS]
  have a1 := w826736 (M := C.w779923) t (C.w911254 κ S)
  rw [e1, C.w611596, e2, C.w611596, ← C.w619036, C.w611596] at a1
  rw [C.w611596]
  linarith [w826736 t S]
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
  have e := Indep.w811358 h c c' (c.inf _ hU _ (c.v027533 (hC j.castSucc))) (c.v027533 (hC
      j.succ)) hV
  rw [v747052.Sub.w972527 V] at e
  calc C.v382616 j U ⊓ C.v382616 j V ≤ C.v382616 j U ⊓ (V ⊔ C.low Unit j) :=
        inf_le_inf_left _ (sup_le_sup_right inf_le_left _)
    _ = C.v382616 j U ⊓ V ⊔ C.low Unit j := (inf_sup_assoc_of_le V (C.w576138 j U)).symm
    _ = U ⊓ C.up Unit j ⊓ V ⊔ C.low Unit j ⊓ V ⊔ C.low Unit j := congrArg (· ⊔ C.low Unit j) e
    _ ≤ C.v382616 j (U ⊓ V) := sup_le (sup_le (le_sup_of_le_left (le_of_eq (inf_right_comm _ _ _)))
        (inf_le_left.trans (C.w576138 j _))) (C.w576138 j _)
end w392143
end w322504
end w357961

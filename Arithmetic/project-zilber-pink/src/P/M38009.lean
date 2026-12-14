module
public import P.M16644
import P.M26432
import P.M44585
import P.M59505
import P.M46035
import P.M28661

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w883580.Field
open w357961 w357961.w080701 w903466

namespace w486860

variable {X : Type*} [w694147 X]

def gen (C : Set X) : ℕ → Set X
  | 0 => {⊤, ⊥}
  | n + 1 => sInf '' 𝒫 (sSup '' 𝒫 Set.image2 (· ⊓ ·) C (gen C n))

theorem w078619 {C : Set X} (hC : C.Finite) : ∀ n, (gen C n).Finite
  | 0 => ((Set.finite_singleton _).insert _)
  | n + 1 => (((hC.image2 _ (w078619 hC n)).powerset.image _).powerset.image _)

theorem w930622 {𝒟 C : Set X} (hCf : C.Finite) (hC : C ⊆ 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟)
    (inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟) (sup : ∀ s : Set X, s.Finite → s ⊆ 𝒟 → sSup s ∈ 𝒟)
    (w570270 : ∀ s : Set X, s.Finite → s ⊆ 𝒟 → sInf s ∈ 𝒟) : ∀ n, gen C n ⊆ 𝒟
  | 0 => by
    rintro _ (rfl | rfl)
    · exact top
    · exact bot
  | n + 1 => by
    have h2 : Set.image2 (· ⊓ ·) C (gen C n) ⊆ 𝒟 := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact inf a (hC ha) b (w930622 hCf hC top bot inf sup w570270 n hb)
    have f2 := hCf.image2 (· ⊓ ·) (w078619 hCf n)
    have h1 : sSup '' 𝒫 Set.image2 (· ⊓ ·) C (gen C n) ⊆ 𝒟 := by
      rintro _ ⟨t, ht, rfl⟩
      exact sup t (f2.subset ht) (fun x hx => h2 (ht hx))
    have f1 := f2.powerset.image sSup
    rintro _ ⟨s, hs, rfl⟩
    exact w570270 s (f1.subset hs) (fun x hx => h1 (hs hx))

theorem w087155 {C : Set X} :
    ∀ (l : List (w560912 X)), (∀ x ∈ l, Set.range x.step ⊆ C) → ∀ a : ℝ,
      (l.foldr (· ⊞₂ ·) 0).step a ∈ gen C l.length
  | [], _, a => by
    rw [List.foldr_nil, w560912.w767154]
    split_ifs <;> simp [gen]
  | x :: l, hl, a => by
    have ih := w087155 l (fun y hy => hl y (List.mem_cons_of_mem x hy))
    have hr : Set.range (l.foldr (· ⊞₂ ·) 0).step ⊆ gen C l.length := by
      rintro _ ⟨b, rfl⟩
      exact ih b
    have hx : Set.range x.step ⊆ C := hl x List.mem_cons_self
    have hm := w560912.w394851 x (l.foldr (· ⊞₂ ·) 0) a
    rw [List.foldr_cons, List.length_cons]
    exact Set.image_mono (Set.powerset_mono.2 (Set.image_mono (Set.powerset_mono.2
      (Set.image2_subset hx hr)))) hm

theorem w659213 (c : ℝ≥0) (S : X) :
    Set.range (c • w560912.v777704 S).step ⊆ insert ⊤ (insert ⊥ {S}) := by
  rintro _ ⟨b, rfl⟩
  by_cases hc : c = 0
  · rw [hc, w560912.v050755, w560912.w276333, ← w560912.v974325, w560912.w767154]
    split_ifs <;> simp
  · rw [w560912.w927538 hc, w560912.w340612]
    split_ifs <;> simp

end w486860

namespace w138169
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem v483019 {k : ℕ} (T : Fin k → h.W.M.Sub Unit) (hT : ∀ j, h.W.v968609 (T j)) :
    ∃ F : Finset (h.W.M.Sub Unit), (∀ U ∈ F, h.W.v968609 U) ∧
      ∀ (c : Fin k → ℝ≥0) (a : ℝ), (w381257 Finset.univ fun j => c j • w560912.v777704 (T j)).step a ∈ F := by
  classical
  set C : Set (h.W.M.Sub Unit) := insert ⊤ (insert ⊥ (Set.range T)) with w517777
  have hCf : C.Finite := ((Set.finite_range T).insert _).insert _
  have top : h.W.v968609 (⊤ : h.W.M.Sub Unit) := v747052.v968609.gen h.W.w558743
  have hsub : w486860.gen C k ⊆ {U | h.W.v968609 U} := by
    refine w486860.w930622 hCf ?_ top (v747052.v968609.bot Unit)
      (fun _ ha _ hb => v747052.v968609.inf ha hb) (fun s hs hs' => w322504.w060036 hs hs')
      (fun s hs hs' => w322504.w297200 hs hs') k
    rintro _ (rfl | rfl | ⟨j, rfl⟩)
    · exact top
    · exact v747052.v968609.bot Unit
    · exact hT j
  refine ⟨(w486860.w078619 hCf k).toFinset, fun U hU => hsub ((Set.Finite.mem_toFinset _).1 hU),
    fun c a => ?_⟩
  rw [Set.Finite.mem_toFinset]
  have hl : ∀ x ∈ (Finset.univ.toList.map fun j => c j • w560912.v777704 (T j)), Set.range x.step ⊆ C := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    refine (w486860.w659213 (c j) (T j)).trans ?_
    rintro _ (rfl | rfl | rfl)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have key := w486860.w087155 _ hl a
  have hlen : (Finset.univ.toList.map fun j => c j • w560912.v777704 (T j)).length = k := by simp
  rw [hlen] at key
  exact key

end w138169

end w883580.Field

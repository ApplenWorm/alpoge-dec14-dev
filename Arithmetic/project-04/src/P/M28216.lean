module

public import P.M84136
public import P.M38654

@[expose] public section

open Finset Matrix
noncomputable section
namespace w357961.v174784.w229177
open v747052 v747052.Sub
variable {M : v747052.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem w538399 {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (w581994 p K).1 ↔ ∀ k, (fun _ => v089970 M.W p x k) ∈ (K k).1 := by
  simp only [w581994, w942522, mem_univ, forall_true_left]
  rfl

theorem w310298 (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    w581994 (fromRows p p') (Sum.elim K K') = w581994 p K ⊓ w581994 p' K' :=
  w998530 fun x => by simp only [w538399, Sub.v695908, w668979, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem w379614 (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    w581994 (fromBlocks p 0 0 p') (Sum.elim K K') = (w581994 p K).w530411 (w581994 p' K') :=
  w998530 fun x => by
    simp only [w538399, w509559, w458368, w237600, add_zero, zero_add, Sum.forall, Sum.elim_inl,
      Sum.elim_inr]

theorem w041185 [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : w581994 p K = ⊤ := by simp [w581994]

theorem w357087 (m : Matrix μ' μ ℚ) (K : κ → M.Sub Unit) :
    ((univ.inf K).pow μ').v663963 m = w581994 (m.submatrix Prod.fst id) (K ∘ (Prod.snd : μ' × κ → κ)) :=
  w998530 fun x => by
    simp only [w538399, v205885, Sub.v998217, w942522, mem_univ, forall_true_left, Prod.forall]
    rfl

theorem w264848 (K : κ → M.Sub Unit) : w581994 (of fun _ (_ : Unit) => 1) K = univ.inf K :=
  inf_congr rfl fun k _ => by
    have : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (v663963 · (K k)) this).trans (w814341 _)

theorem w704815 (U : ι → M.Sub Unit) : w270753 (of fun (_ : Unit) _ => 1) U = univ.sup U :=
  sup_congr rfl fun k _ => by
    have : (of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (Sub.map · (U k)) this).trans (Sub.v117787 _)

theorem w120499 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (w270753 q U).map p = w270753 (p * q) U := by
  unfold w270753
  rw [apply_sup_eq_sup_comp (Sub.map p) (Sub.v732127 p) (Sub.v985778 p)]
  exact sup_congr rfl fun i _ => Sub.v708928 p _ (U i)

theorem w745588 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    w270753 (fromCols q q') (Sum.elim U U') = w270753 q U ⊔ w270753 q' U' := by
  unfold w270753
  rw [← univ_disjSum_univ, sup_disjSum]
  rfl

theorem w080780 (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    w270753 (fromBlocks q 0 0 q') (Sum.elim U U') = (w270753 q U).w530411 (w270753 q' U') := by
  classical
  have h := w182493 (fromRows 1 0 : Matrix (μ ⊕ μ') μ ℚ) (fromRows 0 1 : Matrix (μ ⊕ μ') μ' ℚ)
    (w270753 q U) (w270753 q' U')
  rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.v117787, w120499, w120499] at h
  rw [h, ← w745588, fromRows_mul, fromRows_mul, fromCols_fromRows_eq_fromBlocks]
  simp

theorem w021342 {ν ν' : Type} [Fintype ν] [Fintype ν'] (t : Matrix κ ι ℚ) (X : M.Sub ν) (X' : M.Sub ν')
    (m : Matrix ι ν ℚ) (m' : Matrix κ ν' ℚ) (L : M.Sub Unit) :
    (X.map m ⊔ L.pow ι) ⊓ (X'.map m' ⊔ L.pow κ).v663963 t =
      (X.w530411 X' ⊓ (L.pow κ).v663963 (fromCols (t * m) (-m'))).map (fromCols m 0) ⊔ L.pow ι := by
  have w951282 : ∀ {l}, l ∈ (L.pow ι).1 → v089970 M.W t l ∈ (L.pow κ).1 := fun hl => w458927 t L ⟨_, hl, rfl⟩
  refine w998530 fun x => ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, l, hl, rfl⟩ := v041526.1 h
    obtain ⟨_, ⟨y', hy', rfl⟩, l', hl', e⟩ := v041526.1 (v205885.1 h')
    refine v041526.2 ⟨_, ⟨Sum.elim y y', ⟨⟨hy, hy'⟩, v205885.2 ?_⟩, rfl⟩, l, hl, by simp [w015096]⟩
    have : v089970 M.W (fromCols (t * m) (-m')) (Sum.elim y y') = l' - v089970 M.W t l := by
      rw [map_add] at e
      simp only [w015096, w963817, w680580, Sum.elim_inl, Sum.elim_inr]
      linear_combination (norm := abel) -e
    exact this ▸ (L.pow κ).1.sub_mem hl' (w951282 hl)
  · obtain ⟨_, ⟨z, ⟨hz₀, hz⟩, rfl⟩, l, hl, rfl⟩ := v041526.1 h
    obtain ⟨hy, hy'⟩ := w509559.1 hz₀
    refine ⟨v041526.2 ⟨_, ⟨_, hy, rfl⟩, l, hl, by simp [w015096]⟩, v205885.2 <|
      v041526.2 ⟨_, ⟨_, hy', rfl⟩, _, (L.pow κ).1.add_mem (v205885.1 hz) (w951282 hl), ?_⟩⟩
    simp only [w015096, w963817, w680580, w237600, map_add, add_zero]
    abel

end w357961.v174784.w229177

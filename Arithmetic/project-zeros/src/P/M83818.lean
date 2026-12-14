module

public import P.M17198

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w346616.w205903
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : w541013 L}

theorem w675895 (F : E.w168529) {k w219224 : ℕ} (hk : k < F.r) (w058584 : w219224 = k ∨ w219224 = k + 1) :
    w392675 F w219224 = w381257 Finset.univ fun α : Option (Spec k F.S.r ⊕ Unit) =>
      E.ℛ.w293067 (F.e (v585129 k F.S.r α)) (F.S.N (v585129 k F.S.r α)) (w491099 F w219224 (v585129 k F.S.r α)) := by
  classical
  have hR : F.S.r = F.r := F.r_eq
  have w942730 : k < F.S.r := by omega
  have w753054 : w219224 ≤ F.S.r := by rcases w058584 with rfl | rfl <;> omega
  let g : ℕ → E.w.W.M.F := fun n => E.ℛ.w293067 (F.e n) (F.S.N n) (w491099 F w219224 n)
  let u : Fin (F.S.r + 1) → E.w.W.M.F := fun n => g n
  let idx : Fin w219224 ⊕ Fin (F.S.r + 1 - w219224) → ℕ := fun α =>
    Sum.elim (fun i : Fin w219224 => (i : ℕ)) (fun i : Fin (F.S.r + 1 - w219224) => w219224 + (i : ℕ)) α
  let Γ : Fin w219224 ⊕ Fin (F.S.r + 1 - w219224) → Type := fun α => w778835 E.w.D (F.S.N (idx α))
  let Z : ∀ α, w131897 → Γ α := fun α => w491099 F w219224 (idx α)
  have hU := F.X.w536483 w219224 w753054
  have h1 := w063112.w523873 hU (Equiv.prodAssoc _ _ _).symm
  have h2 := w063112.w812984 h1
  have w512847 : w369767 fun ω α => Z α ω := by
    have h3 := w063112.w523873 h2 (Equiv.sumPiEquivProdPi Γ).symm
    convert h3 using 2 with ω
    funext α
    rcases α with i | i
    · have hi : (i : ℕ) < w219224 := i.isLt
      show w491099 F w219224 (i : ℕ) ω = F.X.X' (i : ℕ) ω
      simp [w491099, hi]
    · have hi : ¬ w219224 + (i : ℕ) < w219224 := by omega
      show w491099 F w219224 (w219224 + (i : ℕ)) ω = F.X.X (w219224 + (i : ℕ)) ω
      simp [w491099, hi]
  obtain ⟨w336062, w222497⟩ := w834876.mp w512847
  have hidx : ∀ α, idx α ≤ F.S.r := by
    intro α; rcases α with i | i
    · have := i.isLt; show (i : ℕ) ≤ F.S.r; omega
    · have := i.isLt; show w219224 + (i : ℕ) ≤ F.S.r; omega
  have w167635 : ∀ α, w521195 (g (idx α)) ∧ v050344 (Z α) (g (idx α)) := by
    intro α
    have ht : w920300.w733139 E.w E.sc E.w229224 E.B F.m' (F.e (idx α)) :=
      ⟨le_trans F.w562341 F.w206267, F.w881334, E.g, E.w654594, E.w989337, w608962 F (idx α)⟩
    have ha : w920300.w668408 E.w E.sc F.m' (F.S.N (idx α)) := F.adm _ (by have := hidx α; omega)
    exact ⟨E.ℛ.w252960 (Z α) ht ha (w336062 α), E.ℛ.fix (Z α) ht ha (w336062 α)⟩
  have : E.w.W.IsDense := E.w.toExt.w175832
  obtain ⟨K, hK, hmem, -⟩ := w525773 w222497 w167635
  have hu : ∀ n, u n ∈ K := by
    intro n
    by_cases hn : (n : ℕ) < w219224
    · exact hmem (.inl ⟨n, hn⟩)
    · obtain ⟨j, hj⟩ : ∃ j, (n : ℕ) = w219224 + j := ⟨n - w219224, by omega⟩
      have hj' : j < F.S.r + 1 - w219224 := by have := n.isLt; omega
      have := hmem (.inr ⟨j, hj'⟩)
      simp only [u, hj]
      exact this
  have hF : ∀ t : Finset (Fin (F.S.r + 1)), w703576.w517465 t u := fun t => ⟨K, hK, fun i _ => hu i⟩
  have hcomp : ∀ {ι : Type} [DecidableEq ι] (e : ι → Fin (F.S.r + 1)) (s : Finset ι),
      (∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) → w381257 s (fun i => u (e i)) = w381257 (s.image e) u := by
    intro ι _ e s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro he
      have hF' : w703576.w517465 (insert a s) (fun i => u (e i)) := ⟨K, hK, fun i _ => hu _⟩
      have w681963 : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj => he i (by simp [hi]) j (by simp [hj])
      have w284325 : e a ∉ s.image e := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro j hj w110581
        exact ha ((he j (by simp [hj]) a (by simp) w110581) ▸ hj)
      rw [hF'.v354434 ha, Finset.image_insert, (hF _).v354434 w284325, ih w681963]
  have hL : w392675 F w219224 = w381257 Finset.univ fun j : Fin F.S.r => u j.castSucc := rfl
  have hcs : ∀ i ∈ (Finset.univ : Finset (Fin F.S.r)), ∀ j ∈ (Finset.univ : Finset (Fin F.S.r)),
      Fin.castSucc i = Fin.castSucc j → i = j := fun i _ j _ h => Fin.castSucc_injective _ h
  have w429305 : (Finset.univ : Finset (Fin F.S.r)).image Fin.castSucc = Finset.univ.erase (Fin.last F.S.r) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨j, rfl⟩; exact Fin.castSucc_ne_last j
    · intro h; exact ⟨n.castPred h, Fin.castSucc_castPred n h⟩
  have hlast : u (Fin.last F.S.r) = 0 := by
    show E.ℛ.w293067 (F.e F.S.r) (F.S.N F.S.r) (w491099 F w219224 F.S.r) = 0
    rw [w001811 F (by omega)]
    exact E.ℛ.zero _ _
  have w551031 : w381257 Finset.univ u = w381257 (Finset.univ.erase (Fin.last F.S.r)) u := by
    rw [(hF _).erase (Finset.mem_univ (Fin.last F.S.r)), hlast, w305512]
  let w880614 : Option (Spec k F.S.r ⊕ Unit) → Fin (F.S.r + 1) := fun α =>
    ⟨v585129 k F.S.r α, by have := w606565 F hk α; omega⟩
  have w369842 : ∀ a ∈ (Finset.univ : Finset (Option (Spec k F.S.r ⊕ Unit))), ∀ b ∈ Finset.univ,
      w880614 a = w880614 b → a = b := by
    intro a _ b _ hab
    have h : v585129 k F.S.r a = v585129 k F.S.r b := congrArg Fin.val hab
    rcases a with _ | ((i | i) | ⟨⟩) <;> rcases b with _ | ((j | j) | ⟨⟩) <;> simp only [v585129] at h <;>
      (try have := i.isLt) <;> (try have := j.isLt) <;>
      first | rfl | omega | (congr 2; congr 1; exact Fin.ext (by omega))
  have w393706 : (Finset.univ : Finset (Option (Spec k F.S.r ⊕ Unit))).image w880614 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro n
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hn := n.isLt
    rcases lt_trichotomy (n : ℕ) k with h | h | h
    · exact ⟨some (.inl (.inl ⟨n, h⟩)), Fin.ext rfl⟩
    · exact ⟨none, Fin.ext (by simp [w880614, v585129, h])⟩
    · by_cases h1 : (n : ℕ) = k + 1
      · exact ⟨some (.inr ()), Fin.ext (by simp [w880614, v585129, h1])⟩
      · exact ⟨some (.inl (.inr ⟨n - k - 2, by omega⟩)), Fin.ext (by simp [w880614, v585129]; omega)⟩
  show w392675 F w219224 = w381257 Finset.univ fun α => u (w880614 α)
  rw [hcomp w880614 Finset.univ w369842, w393706, hL, hcomp Fin.castSucc Finset.univ hcs, w429305, ← w551031]

end w920300.w541013.w346616.w205903

end

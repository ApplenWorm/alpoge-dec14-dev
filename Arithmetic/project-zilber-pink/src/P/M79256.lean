module
public import P.M19182
public import P.M34807
import P.M74056
import P.M76719
import P.M06101
import P.M03106
import P.M50030
import P.M25480
import P.M62551
import P.M68071
import P.M74183
import P.M10674

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace w883580.Field.v690086.w061133
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580.Field w883580.Field.v690086 w883580

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem v643380 {Γ : Type} (Z : w131897 → Γ) : v050344 Z (0 : h.W.M.F) ∧ w521195 (0 : h.W.M.F) :=
  (w471628 h Z).zero

theorem w206583 (x : h.W.M.F) : w530770 x x = w225675 x ^ 2 := by
  unfold w530770
  rw [dist_self]
  ring

theorem w935995 (x : h.W.M.F) : w530770 x 0 = 0 := by
  unfold w530770 w225675
  rw [dist_self]
  ring

theorem w353589 {Γ₁ Γ₂ : Type} {Z₁ : w131897 → Γ₁} {Z₂ : w131897 → Γ₂} (hi : Indep Z₁ Z₂) {a a' b b' : h.W.M.F}
    (ha : v050344 Z₁ a ∧ w521195 a) (ha' : v050344 Z₁ a' ∧ w521195 a') (hb : v050344 Z₂ b ∧ w521195 b) (hb' : v050344 Z₂ b' ∧ w521195 b') :
    dist (a ⊞₂ b) (a' ⊞₂ b') ^ 2 = dist a a' ^ 2 + dist b b' ^ 2 ∧
      (a ⊞₂ b) ⊞₂ (a' ⊞₂ b') = (a ⊞₂ a') ⊞₂ (b ⊞₂ b') := by
  have hP : w380137 fun _ : Unit => v908891 Z₁ Z₂ := by
    refine ⟨fun _ => Loc.v908891 hi.1 hi.2.1, fun c => ?_⟩
    rw [Fintype.prod_unique]
    congr 1
    funext ω
    exact propext ⟨fun hω => hω default, fun hω u => by cases u; exact hω⟩
  have hS := w935828 hP (fun _ => hi)
  have huniv : (Finset.univ : Finset (Unit ⊕ Unit)) = {Sum.inl (), Sum.inr ()} := by
    ext x
    cases x <;> simp
  have w713276 : (Sum.inl () : Unit ⊕ Unit) ≠ Sum.inr () := Sum.inl_ne_inr
  have key := w734171 h hS (x := Sum.elim (fun _ => a) (fun _ => b))
    (x' := Sum.elim (fun _ => a') (fun _ => b')) (fun k => by cases k; exacts [ha, hb])
    (fun k => by cases k; exacts [ha', hb'])
  rw [huniv] at key
  simp only [w352282.w853008 w713276, Finset.sum_pair w713276, Sum.elim_inl, Sum.elim_inr] at key
  exact key

theorem w833850 {Γ₁ Γ₂ : Type} {Z₁ : w131897 → Γ₁} {Z₂ : w131897 → Γ₂} (hi : Indep Z₁ Z₂) {a a' b b' : h.W.M.F}
    (ha : v050344 Z₁ a ∧ w521195 a) (ha' : v050344 Z₁ a' ∧ w521195 a') (hb : v050344 Z₂ b ∧ w521195 b) (hb' : v050344 Z₂ b' ∧ w521195 b') :
    w530770 (a ⊞₂ b) (a' ⊞₂ b') = w530770 a a' + w530770 b b' := by
  have h1 := (w353589 h hi ha ha' hb hb').1
  have h2 := (w353589 h hi ha (v643380 h Z₁) hb (v643380 h Z₂)).1
  have h3 := (w353589 h hi ha' (v643380 h Z₁) hb' (v643380 h Z₂)).1
  simp only [w360789] at h2 h3
  simp only [w530770, w225675]
  rw [h1, h2, h3]
  ring

theorem w759027 {κ : Type} [Fintype κ] {Γ : κ → Type} {w975236 : ∀ k, w131897 → Γ k} (hX : w380137 w975236)
    (a b : κ → h.W.M.F) (ha : ∀ k, v050344 (w975236 k) (a k) ∧ w521195 (a k)) (hb : ∀ k, v050344 (w975236 k) (b k) ∧ w521195 (b k)) :
    w530770 (w381257 Finset.univ a) (w381257 Finset.univ b) = ∑ k, w530770 (a k) (b k) := by
  have hz : w381257 Finset.univ (fun _ : κ => (0 : h.W.M.F)) = 0 := by
    unfold w381257
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.foldr_cons, ih, w360789]
  have h0 : ∀ k, v050344 (w975236 k) (0 : h.W.M.F) ∧ w521195 (0 : h.W.M.F) := fun k => v643380 h (w975236 k)
  have h1 := w780726 h hX a b ha hb
  have h2 := w780726 h hX a (fun _ => 0) ha h0
  have h3 := w780726 h hX b (fun _ => 0) hb h0
  rw [hz] at h2 h3
  simp only [w530770, w225675]
  rw [h1, h2, h3, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]

end w883580.Field.v690086.w061133

namespace w883580.Field.v690086
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580.Field w883580

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

variable {sc : w816080} {κ : Type} [Fintype κ] [DecidableEq κ] {M : κ → ℕ} [∀ k, NeZero (M k)]
  {a : κ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ k, w.w464112 sc (M k) (a k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
  [∀ k, DecidableEq (Θ k)] (X : ∀ k, w131897 → w778835 w.D (M k)) (V : ∀ k, w131897 → Θ k) {Δ : Type} (Z : w131897 → Δ)
  (S : w.W.M.F)

theorem w178017.w805598 (hX : ∀ k, w369767 (X k)) :
    (∀ k, v050344 (X k) (w.w713064 (J k) (X k)) ∧ w521195 (w.w713064 (J k) (X k))) ∧
      v050344 (fun o k => X k o) (w.w551967 J X) ∧ w521195 (w.w551967 J X) := by
  have hk : ∀ k, v050344 (X k) (w.w713064 (J k) (X k)) ∧ w521195 (w.w713064 (J k) (X k)) := fun k =>
    (w471628 w.tov166225 (X k)).w381257 fun τ' _ =>
      ⟨(w178017.w223076.w228972 w (J k τ').tow223076).eqv.v062926 (hX k),
        (w178017.w223076.w228972 w (J k τ').tow223076).w252960 _ (hX k)⟩
  exact ⟨hk, (w471628 w.tov166225 (fun o k => X k o)).w381257 fun k _ =>
    ⟨(hk k).1.mono fun ω ω' hω => congrFun hω k, (hk k).2⟩⟩

theorem w178017.w219260 (w090455 : w369767 fun o k => (X k o, V k o)) :
    (v050344 (fun o k => (X k o, V k o)) (w.w551967 J X) ∧ w521195 (w.w551967 J X)) ∧
      (v050344 (fun o k => (X k o, V k o)) (w851296 w.W fun o k => V k o) ∧ w521195 (w851296 w.W fun o k => V k o)) ∧
      Indep (fun o k => X k o) (fun o k => V k o) ∧
      (v050344 (fun o k => X k o) (w.w551967 J X) ∧ w521195 (w.w551967 J X)) ∧
      (v050344 (fun o k => V k o) (w851296 w.W fun o k => V k o) ∧ w521195 (w851296 w.W fun o k => V k o)) ∧
      Loc (fun o k => V k o) := by
  obtain ⟨hU, hE⟩ := w834876.mp w090455
  have w123109 : ∀ k, w369767 (X k) := fun k => w063112.w812984 (E := X k) (E' := V k) (hU k)
  have hy := (w.w805598 J X w123109).2
  have w493827 : w704569 (fun o k => X k o) (fun o k => (X k o, V k o)) := fun ω ω' hω =>
    funext fun k => congrArg Prod.fst (congrFun hω k)
  have w320070 : w704569 (fun o k => V k o) (fun o k => (X k o, V k o)) := fun ω ω' hω =>
    funext fun k => congrArg Prod.snd (congrFun hω k)
  have w833823 : Loc (fun o k => V k o) := Loc.w966344 w090455.1 w320070
  have w737560 : v050344 (fun o k => V k o) (w851296 w.W fun o k => V k o) ∧ w521195 (w851296 w.W fun o k => V k o) :=
    ⟨w866599 w833823, w386961 w833823⟩
  have hind : Indep (fun o k => X k o) (fun o k => V k o) :=
    w645911 hE (A := X) (B := V) (fun k ω ω' hω => congrArg Prod.fst hω)
      (fun k ω ω' hω => congrArg Prod.snd hω) (fun k => w369767.v255836 (E := X k) (E' := V k) (hU k))
  exact ⟨⟨hy.1.mono w493827, hy.2⟩, ⟨w737560.1.mono w320070, w737560.2⟩, hind, hy, w737560, w833823⟩

theorem w178017.w636654 (w090455 : w369767 fun o k => (X k o, V k o)) (w512847 : Indep (fun o k => (X k o, V k o)) Z)
    (hS : w521195 S ∧ v050344 Z S) :
    (w.w551967 J X ⊞₂ w851296 w.W (fun o k => V k o)) ⊞₂ S = (w.w551967 J X ⊞₂ S) ⊞₂ w851296 w.W (fun o k => V k o) := by
  obtain ⟨hyA, w199336, -⟩ := w.w219260 J X V w090455
  have key := (w061133.w353589 w.tov166225 w512847 hyA w199336 ⟨hS.2, hS.1⟩ (w061133.v643380 w.tov166225 Z)).2
  simp only [w360789] at key
  exact key.symm

theorem w178017.w811631 (w090455 : w369767 fun o k => (X k o, V k o)) (w512847 : Indep (fun o k => (X k o, V k o)) Z)
    (hS : w521195 S ∧ v050344 Z S) (N₀ : ℕ) {θ : ℝ}
    (hθ : ∀ k, w530770 (w.w713064 (J k) (X k)) (w851296 w.W (fun o => w909024 (w.v072991 1) N₀ (w.w623945 1 (X k) o))) ≤ θ) :
    w530770 ((w.w551967 J X ⊞₂ S) ⊞₂ w851296 w.W (fun o k => V k o))
             (w851296 w.W (fun o k => (w909024 (w.v072991 1) N₀ (w.w623945 1 (X k) o), V k o))) ≤
      ∑ k, Real.log (Fintype.card (Θ k)) + Fintype.card κ * θ := by
  rw [← w.w636654 J X V Z S w090455 w512847 hS]
  obtain ⟨hU, hE⟩ := w834876.mp w090455
  have w123109 : ∀ k, w369767 (X k) := fun k => w063112.w812984 (E := X k) (E' := V k) (hU k)
  have w379928 : ∀ k, Indep (X k) (V k) := fun k => w369767.v255836 (E := X k) (E' := V k) (hU k)
  have w638761 := (w.w805598 J X w123109).1
  obtain ⟨hyA, w199336, -⟩ := w.w219260 J X V w090455
  have hiv : ∀ k, w704569 (fun o => w909024 (w.v072991 1) N₀ (w.w623945 1 (X k) o)) (X k) := fun k ω ω' hω => by
    simp only [w178017.w623945, hω]
  have w015511 : ∀ k, w704569 (v908891 (fun o => w909024 (w.v072991 1) N₀ (w.w623945 1 (X k) o)) (V k))
      (fun o => (X k o, V k o)) := fun k ω ω' hω => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hω
    exact Prod.ext (hiv k ω ω' h1) h2
  have w601425 : ∀ k, w704569 (V k) (fun o => (X k o, V k o)) := fun k ω ω' hω => congrArg Prod.snd hω
  have hXE : ∀ k, w704569 (X k) (fun o => (X k o, V k o)) := fun k ω ω' hω => congrArg Prod.fst hω
  have hLE : ∀ k, Loc (fun o => (X k o, V k o)) := fun k => (hU k).1
  have w833823 : ∀ k, Loc (V k) := fun k => Loc.w966344 (hLE k) (w601425 k)
  have w862032 : ∀ k, Loc (v908891 (fun o => w909024 (w.v072991 1) N₀ (w.w623945 1 (X k) o)) (V k)) := fun k =>
    Loc.w966344 (hLE k) (w015511 k)
  have w944725 : ∀ k, Loc (fun o => w909024 (w.v072991 1) N₀ (w.w623945 1 (X k) o)) := fun k => Loc.w966344 (w123109 k).1 (hiv k)
  have w583444 : w380137 V := w999363 hE w601425
  have w779583 : w380137 fun k => v908891 (fun o => w909024 (w.v072991 1) N₀ (w.w623945 1 (X k) o)) (V k) :=
    w999363 hE w015511
  have w737560 : w851296 w.W (fun o k => V k o) = w381257 Finset.univ fun k => w851296 w.W (V k) :=
    (w950493 w.tov166225 w583444 w833823).symm
  have hF' : w851296 w.W (fun o k => (w909024 (w.v072991 1) N₀ (w.w623945 1 (X k) o), V k o)) =
      w381257 Finset.univ fun k => w851296 w.W (v908891 (fun o => w909024 (w.v072991 1) N₀ (w.w623945 1 (X k) o)) (V k)) :=
    (w950493 w.tov166225 w779583 w862032).symm
  have w681542 : ∀ k, v050344 (fun o => (X k o, V k o)) (w.w713064 (J k) (X k)) ∧ w521195 (w.w713064 (J k) (X k)) := fun k =>
    ⟨(w638761 k).1.mono (hXE k), (w638761 k).2⟩
  have w357609 : ∀ k, v050344 (fun o => (X k o, V k o)) (w851296 w.W (V k)) ∧ w521195 (w851296 w.W (V k)) := fun k =>
    ⟨(w866599 (w833823 k)).mono (w601425 k), w386961 (w833823 k)⟩
  have hP : w.w551967 J X ⊞₂ w851296 w.W (fun o k => V k o) =
      w381257 Finset.univ fun k => w.w713064 (J k) (X k) ⊞₂ w851296 w.W (V k) := by
    rw [w737560]
    exact w532806 w.tov166225 hE _ _ w681542 w357609
  have hPc : v050344 (fun o k => (X k o, V k o)) (w.w551967 J X ⊞₂ w851296 w.W (fun o k => V k o)) ∧
      w521195 (w.w551967 J X ⊞₂ w851296 w.W (fun o k => V k o)) :=
    (w471628 w.tov166225 _).box _ hyA _ w199336
  have w335092 : Loc (fun o k => (w909024 (w.v072991 1) N₀ (w.w623945 1 (X k) o), V k o)) :=
    Loc.w966344 w090455.1 fun ω ω' hω => funext fun k => w015511 k ω ω' (congrFun hω k)
  have w733988 : v050344 (fun o k => (X k o, V k o)) (w851296 w.W (fun o k => (w909024 (w.v072991 1) N₀ (w.w623945 1 (X k) o), V k o))) ∧
      w521195 (w851296 w.W (fun o k => (w909024 (w.v072991 1) N₀ (w.w623945 1 (X k) o), V k o))) :=
    ⟨(w866599 w335092).mono fun ω ω' hω => funext fun k => w015511 k ω ω' (congrFun hω k), w386961 w335092⟩
  have e1 := w061133.w833850 w.tov166225 w512847 hPc w733988 ⟨hS.2, hS.1⟩ (w061133.v643380 w.tov166225 Z)
  rw [w360789, w061133.w935995, add_zero] at e1
  rw [e1, hP, hF']
  have w880555 : ∀ k, v050344 (fun o => (X k o, V k o))
      (w851296 w.W (v908891 (fun o => w909024 (w.v072991 1) N₀ (w.w623945 1 (X k) o)) (V k))) ∧
      w521195 (w851296 w.W (v908891 (fun o => w909024 (w.v072991 1) N₀ (w.w623945 1 (X k) o)) (V k))) := fun k =>
    ⟨(w866599 (w862032 k)).mono (w015511 k), w386961 (w862032 k)⟩
  rw [w061133.w759027 w.tov166225 hE _ _ (fun k => (w471628 w.tov166225 _).box _ (w681542 k) _ (w357609 k))
    w880555]
  have hk : ∀ k, w530770 (w.w713064 (J k) (X k) ⊞₂ w851296 w.W (V k))
      (w851296 w.W (v908891 (fun o => w909024 (w.v072991 1) N₀ (w.w623945 1 (X k) o)) (V k))) ≤
      θ + Real.log (Fintype.card (Θ k)) := by
    intro k
    have w940844 : Indep (fun o => w909024 (w.v072991 1) N₀ (w.w623945 1 (X k) o)) (V k) :=
      (w379928 k).mono (hiv k) fun _ _ h => h
    rw [(w878789 (W := w.W) w940844).1]
    rw [w061133.w833850 w.tov166225 (w379928 k) (w638761 k) ⟨w866599 (w944725 k) |>.mono (hiv k), w386961 (w944725 k)⟩
      ⟨w866599 (w833823 k), w386961 (w833823 k)⟩ ⟨w866599 (w833823 k), w386961 (w833823 k)⟩]
    rw [w061133.w206583, w761826 (w833823 k)]
    exact add_le_add (hθ k) (w883580.w340130 (w833823 k))
  refine (Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem w178017.w404162 (w090455 : w369767 fun o k => (X k o, V k o)) (w512847 : Indep (fun o k => (X k o, V k o)) Z)
    (hS : w521195 S ∧ v050344 Z S) :
    w225675 ((w.w551967 J X ⊞₂ S) ⊞₂ w851296 w.W (fun o k => V k o)) ^ 2 =
      w225675 (w.w551967 J X) ^ 2 + w225675 S ^ 2 + H (fun o k => V k o) := by
  rw [← w.w636654 J X V Z S w090455 w512847 hS]
  obtain ⟨hyA, w199336, hind, w793224, w626945, w833823⟩ := w.w219260 J X V w090455
  have hPc : v050344 (fun o k => (X k o, V k o)) (w.w551967 J X ⊞₂ w851296 w.W (fun o k => V k o)) ∧
      w521195 (w.w551967 J X ⊞₂ w851296 w.W (fun o k => V k o)) :=
    (w471628 w.tov166225 _).box _ hyA _ w199336
  have e1 := w061133.w833850 w.tov166225 w512847 hPc hPc ⟨hS.2, hS.1⟩ ⟨hS.2, hS.1⟩
  have e2 := w061133.w833850 w.tov166225 hind w793224 w793224 w626945 w626945
  simp only [w061133.w206583] at e1 e2
  rw [e1, e2, w761826 w833823]
  ring

theorem w178017.w001817 (w090455 : w369767 fun o k => (X k o, V k o)) (w512847 : Indep (fun o k => (X k o, V k o)) Z)
    (hS : w521195 S ∧ v050344 Z S) :
    (w.w551967 J X ⊞₂ w851296 w.W (fun o k => V k o)) ⊞₂ S = (w.w551967 J X ⊞₂ S) ⊞₂ w851296 w.W (fun o k => V k o) :=
  w.w636654 J X V Z S w090455 w512847 hS

end w883580.Field.v690086


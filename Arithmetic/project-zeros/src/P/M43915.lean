module
public import P.M78387
public import P.M10520
public import P.M67785
public import P.M27969

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

def w603319 {σ : Type} {N : ℕ} {Δ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ}
    (X : ∀ k, ZMod (Q k)) (d : Δ) : ∀ k, ZMod (Q k) :=
  fun k => X k + ((t d k : ℤ) : ZMod (Q k))

def w576538 {σ : Type} [DecidableEq σ] {N : ℕ} (ch : Finset σ) {Q P : σ × Fin N → ℕ}
    (B : ∀ k, ZMod (Q k)) (X : ∀ k, ZMod (P k)) : ∀ k, ZMod (Q k) :=
  fun k => if k.1 ∈ ch then B k else B k + ((X k).val : ZMod (Q k))

namespace w559645

open w357961.w080701.w063112

section w200342

theorem w887097 {m n : ℕ} [NeZero m] (hmn : m = n) (x : ZMod m) (z : ℤ) :
    (((x + (z : ZMod m)).val : ℕ) : ZMod n) = ((x.val : ℕ) : ZMod n) + (z : ZMod n) := by
  subst hmn
  simp only [ZMod.natCast_zmod_val]

theorem w758709 {m n : ℕ} [NeZero m] (hmn : m = n) (x : ZMod m) :
    (((x.val : ℕ) : ZMod n)).val = x.val := by
  subst hmn
  simp only [ZMod.natCast_zmod_val]

theorem w279046 {σ : Type} {N : ℕ} {Δ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ}
    (d : Δ) : Function.Bijective fun X : (∀ k, ZMod (Q k)) => w603319 t X d := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun X k => X k - ((t d k : ℤ) : ZMod (Q k)), fun X => ?_, fun X => ?_⟩ <;>
  · funext k
    simp [w603319]

theorem w013279 {σ : Type} [DecidableEq σ] {N : ℕ} (ch : Finset σ) {Q P : σ × Fin N → ℕ}
    (X : ∀ k, ZMod (P k)) : Function.Bijective fun B : (∀ k, ZMod (Q k)) => w576538 ch B X := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun B k => if k.1 ∈ ch then B k else B k - ((X k).val : ZMod (Q k)), fun B => ?_, fun B => ?_⟩ <;>
  · funext k
    by_cases hk : k.1 ∈ ch <;> simp [w576538, hk]

end w200342

section Box

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' w856897 : σ → ℕ)

def w595512 (p : (∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) × w546849 N ch q w856897) :
    ∀ k : σ × Fin N, ZMod (q k.1) :=
  w162626 N ch q q' w856897 (p.2, w967665 N ch q q' p.1)

def w105704 {Δ : Type} (t : Δ → σ × Fin N → ℤ)
    (p : (∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) × w546849 N ch q w856897) (d : Δ) :
    (∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) × w546849 N ch q w856897 :=
  (w603319 t p.1 d, p.2)

theorem w101770 {Δ : Type} (t : Δ → σ × Fin N → ℤ) (ht : ∀ d k, k.1 ∈ ch → t d k = 0)
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (p : (∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) × w546849 N ch q w856897) (d : Δ) :
    w595512 N ch q q' w856897 (w105704 N ch q q' w856897 t p d) = w603319 t (w595512 N ch q q' w856897 p) d := by
  funext k
  by_cases hk : k.1 ∈ ch
  · simp [w595512, w105704, w162626, w967665, w603319, hk, ht d k hk]
  · simp only [w595512, w105704, w162626, w967665, w603319, dif_neg hk]
    exact w887097 (by simp [w686745, hk]) _ _

theorem w129246 [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Q : σ × Fin N → ℕ}
    (a : ∀ k, ZMod (Q k)) (p : (∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) × w546849 N ch q w856897) :
    w576538 ch a (w595512 N ch q q' w856897 p) = w576538 ch a p.1 := by
  funext k
  by_cases hk : k.1 ∈ ch
  · simp [w576538, hk]
  · simp only [w576538, hk, if_false, w595512, w162626, dif_neg hk, w967665]
    rw [w758709 (by simp [w686745, hk]) (p.1 k)]

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (w856897 α)]

theorem w122404 (X : w131897 → (∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) × w546849 N ch q w856897)
    (hX : w369767 X) : w369767 fun o => w595512 N ch q q' w856897 (X o) := by
  have hX' : w369767 (v908891 (fun o => (X o).1) (fun o => (X o).2)) := hX
  obtain ⟨h1, h2, h3⟩ := w250976.mp hX'
  have hi : Indep (fun o => (X o).2) (fun o => w967665 N ch q q' (X o).1) :=
    h3.symm.mono (w656511 _) (fun a b hab => congrArg (w967665 N ch q q') hab)
  have hp : w369767 (v908891 (fun o => (X o).2) (fun o => w967665 N ch q q' (X o).1)) :=
    w250976.mpr ⟨h2, w466073 N ch q q' _ h1, hi⟩
  exact w649529 N ch q q' w856897 _ hp

def w045204 {w : w178017} (y : w889322 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    w889322 w ((∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) × w546849 N ch q w856897) :=
  v477383.add (y.v663963 (w595512 N ch q q' w856897) (w122404 N ch q q' w856897))
    (v477383.w062687 ρ Prod.snd v477383.v665726)

theorem w231537 {w : w178017} (y : w889322 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    (Z : w131897 → ∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) (w512847 : w369767 Z) :
    (v477383.push (w045204 N ch q q' w856897 y ρ)).Y Z = (w918634 N ch q q' w856897 y ρ).Y Z := by
  obtain ⟨U, hU, w129980⟩ := w264918 (w546849 N ch q w856897) (show Loc Z ∧ _ from w512847).1
  have hex : ∃ U : w131897 → w546849 N ch q w856897, w369767 (v908891 Z U) :=
    ⟨U, w250976.mpr ⟨w512847, hU, w129980.symm⟩⟩
  have hs : w369767 (v908891 hex.choose Z) := by
    obtain ⟨h1, h2, h3⟩ := w250976.mp hex.choose_spec
    exact w250976.mpr ⟨h2, h1, h3.symm⟩
  rw [w479969 N ch q q' w856897 y ρ hex.choose Z hs]
  show v477383.w085893 (w045204 N ch q q' w856897 y ρ) Z = _
  unfold v477383.w085893
  rw [dif_pos hex]
  show w831599 Z (y.Y (fun o => w595512 N ch q q' w856897 (Z o, hex.choose o)) ⊞₂
    ((0 : w.A.M.F) ⊞₂ ρ • w851296 w.A.tow058570 fun o => hex.choose o)) = _
  rw [w305512]
  rfl

theorem w999646 {w : w178017} (y : w889322 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    v477383.w623087 (v477383.push (w045204 N ch q q' w856897 y ρ)) (w918634 N ch q q' w856897 y ρ) 0 := by
  intro Z w512847
  rw [w231537 N ch q q' w856897 y ρ Z w512847, dist_self]

end Box

end w559645

theorem w701846 {w : w178017} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' w856897 : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (w856897 α)]
    (y : w889322 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {Δ : Type} [Fintype Δ] (η : w889322 w Δ)
    (t : Δ → σ × Fin N → ℤ) (ht : ∀ d k, k.1 ∈ ch → t d k = 0) (δ : ℝ)
    (h : Le (w603319 t) y η δ) : Le (w603319 t) (w918634 N ch q q' w856897 y ρ) η δ := by
  have hb : ∀ d : Δ, Function.Bijective fun a => w559645.w105704 N ch q q' w856897 t a d :=
    fun d => (w559645.w279046 t d).prodMap Function.bijective_id
  have hF : Le (w559645.w105704 N ch q q' w856897 t)
      (y.v663963 (w559645.w595512 N ch q q' w856897) (w559645.w122404 N ch q q' w856897)) η δ := by
    refine ⟨hb, fun A X w611673 => ?_⟩
    obtain ⟨hA, hX, hi⟩ := w250976.mp w611673
    have hgA : w369767 (v908891 (fun o => w559645.w595512 N ch q q' w856897 (A o)) X) :=
      w250976.mpr ⟨w559645.w122404 N ch q q' w856897 A hA, hX,
        hi.mono (fun a b hab => congrArg (w559645.w595512 N ch q q' w856897) hab)
          (w357961.w080701.w063112.w656511 X)⟩
    have w990265 : (fun o => w559645.w595512 N ch q q' w856897 (w559645.w105704 N ch q q' w856897 t (A o) (X o))) =
        fun o => w603319 t (w559645.w595512 N ch q q' w856897 (A o)) (X o) :=
      funext fun o => w559645.w101770 N ch q q' w856897 t ht (A o) (X o)
    have hy := h.2 _ X hgA
    show dist (y.Y (fun o => w559645.w595512 N ch q q' w856897 (A o)) ⊞₂ η.Y X)
      (y.Y (fun o => w559645.w595512 N ch q q' w856897 (w559645.w105704 N ch q q' w856897 t (A o) (X o))) ⊞₂
        η.Y X) ≤ δ
    rw [w990265]
    exact hy
  have hP : Le (w559645.w105704 N ch q q' w856897 t)
      (v477383.w062687 ρ Prod.snd (v477383.v665726 : w889322 w ((∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) ×
        w546849 N ch q w856897))) (v477383.v665726 : w889322 w Δ) 0 :=
    v477383.w051597.w076592 hb ρ Prod.snd (fun _ _ => rfl)
  have hn : v477383.w623087 (v477383.add η v477383.v665726) η 0 := by
    intro X _
    show dist (η.Y X ⊞₂ (0 : w.A.M.F)) (η.Y X) ≤ 0
    rw [w360789, dist_self]
  have hH := v477383.w958393 (v477383.v637389 hF hP) hn
  have w489992 := v477383.w432844 (w643525 := w603319 t) (fun d => w559645.w279046 t d)
    (fun _ _ => rfl) hH
  exact v477383.w879698 (v477383.w257263 w489992 (w559645.w999646 N ch q q' w856897 y ρ)) (by norm_num)

theorem w829840 {w : w178017} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' w856897 : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (w856897 α)]
    (y : w889322 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {Q : σ × Fin N → ℕ} [∀ k, NeZero (Q k)]
    (ξ : w889322 w (∀ k, ZMod (Q k))) (δ : ℝ) (h : Le (w576538 ch) ξ y δ) :
    Le (w576538 ch) ξ (w918634 N ch q q' w856897 y ρ) δ := by
  have hb : ∀ p : (∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) × w546849 N ch q w856897,
      Function.Bijective fun a : (∀ k, ZMod (Q k)) => w576538 ch a p.1 :=
    fun p => w559645.w013279 ch p.1
  have hF : Le (fun (a : ∀ k, ZMod (Q k))
      (p : (∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) × w546849 N ch q w856897) => w576538 ch a p.1) ξ
      (y.v663963 (w559645.w595512 N ch q q' w856897) (w559645.w122404 N ch q q' w856897)) δ := by
    refine ⟨hb, fun A X w611673 => ?_⟩
    obtain ⟨hA, hX, hi⟩ := w250976.mp w611673
    have w711106 : w369767 (v908891 A fun o => w559645.w595512 N ch q q' w856897 (X o)) :=
      w250976.mpr ⟨hA, w559645.w122404 N ch q q' w856897 X hX,
        hi.mono (w357961.w080701.w063112.w656511 A)
          (fun a b hab => congrArg (w559645.w595512 N ch q q' w856897) hab)⟩
    have w990265 : (fun o => w576538 ch (A o) (X o).1) =
        fun o => w576538 ch (A o) (w559645.w595512 N ch q q' w856897 (X o)) :=
      funext fun o => (w559645.w129246 N ch q q' w856897 (A o) (X o)).symm
    have hy := h.2 A _ w711106
    show dist (ξ.Y A ⊞₂ y.Y (fun o => w559645.w595512 N ch q q' w856897 (X o)))
      (ξ.Y (fun o => w576538 ch (A o) (X o).1) ⊞₂ y.Y (fun o => w559645.w595512 N ch q q' w856897 (X o))) ≤ δ
    rw [w990265]
    exact hy
  have hP : Le (fun (a : ∀ k, ZMod (Q k))
      (p : (∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) × w546849 N ch q w856897) => w576538 ch a p.1)
      (v477383.v665726 : w889322 w (∀ k, ZMod (Q k)))
      (v477383.w062687 ρ Prod.snd (v477383.v665726 : w889322 w ((∀ k : σ × Fin N, ZMod (w686745 N ch q q' k)) ×
        w546849 N ch q w856897))) 0 :=
    ⟨hb, fun _ _ _ => le_of_eq (dist_self _)⟩
  have hn : v477383.w623087 (v477383.add ξ v477383.v665726) ξ 0 := by
    intro X _
    show dist (ξ.Y X ⊞₂ (0 : w.A.M.F)) (ξ.Y X) ≤ 0
    rw [w360789, dist_self]
  have hH := v477383.w257263 (v477383.v637389 hF hP) hn
  have w489992 := v477383.w892136 (w643525 := w576538 ch) (fun _ _ => rfl) hH
  exact v477383.w879698 (v477383.w958393 w489992 (w559645.w999646 N ch q q' w856897 y ρ)) (by norm_num)

end w920300

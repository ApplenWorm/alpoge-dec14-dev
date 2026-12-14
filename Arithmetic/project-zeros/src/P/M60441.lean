module

public import P.M00513
public import P.M08298
import P.M19871
import P.M70864
public import P.M48550
import P.M47067
import P.M91936
import P.M62551
import P.M28661
import P.M74183
import P.M70893
import P.M68071
import P.M26091
import P.M73837
import P.M59184
import P.M01722
import P.M71103
import P.M94857

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

def w919121 (q : Φ × Fin (r + 1) → ℕ) :
    (∀ α : Φ × Fin (r + 1), ZMod (q α)) ≃ ∀ φ : Φ, ∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)) where
  toFun A φ β := A (φ, β.2)
  invFun B α := B α.1 ((), α.2)
  left_inv _ := rfl
  right_inv _ := rfl

namespace w670515

theorem w642262 {Γ ι : Type} (Z : w131897 → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ w816920 w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ w816920 w.A Z := by
  induction l with
  | nil => exact (w471628 w.A Z).zero
  | cons i l ih => exact (w471628 w.A Z).box _ (hu i) _ ih

theorem w193613 {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, w131897 → Γ k} (w512847 : w380137 Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ w816920 w.A (Z k)) :
    w381257 Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => w381257 Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, w903466.w360789]
  | cons i l ih =>
    show w381257 Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      w381257 Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => w381257 Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((w734171 w.A w512847 (fun k => hu k i)
      fun k => w642262 (Z k) l (u k) fun j => hu k j).2).symm

theorem w032422 {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, w131897 → Γ k} (w512847 : w380137 Z)
    (s : Finset ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ w816920 w.A (Z k)) :
    w381257 Finset.univ (fun k => w381257 s (u k)) = w381257 s fun i => w381257 Finset.univ fun k => u k i :=
  w193613 w512847 s.toList u hu

theorem w024786 {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • w381257 s x = w381257 s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact w903466.v171606 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [w903466.w658576, ih]

variable {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem w123048 (v : v617641) :
    v527728 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => w177996 a.2 (w927692 v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // w177996 a.2 (w927692 v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((w927692 v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [w177996]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [w177996] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem w498728 (v : v617641) (ρ₀ : ℝ≥0) (Y : w889322 w (∀ α, ZMod (q α)))
    (X : w131897 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : w369767 X) :
    Y.Y (fun o => w177996 (X o).2 (w927692 v (lift (X o).1))) ∈ w816920 w.A X ∧
      (∀ i, (w851296 w.A.tow058570 fun o => w242337 i (X o).2) ∈ w816920 w.A X) ∧
      ρ₀ • w851296 w.A.tow058570 (fun o => (X o).2) ∈ w816920 w.A X := by
  have hu : w369767 fun o => w177996 (X o).2 (w927692 v (lift (X o).1)) := hX.comp (w123048 v)
  have hL : ∀ i, Loc fun o => w242337 i (X o).2 := fun i => hX.1.comp fun x => w242337 i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  refine ⟨⟨(Y.fix _ hu).mono fun ω ω' h => by simp only [h], Y.mean _ hu⟩,
    fun i => ⟨(w866599 (hL i)).mono fun ω ω' h => by simp only [h], (w386961 (hL i)).v463997⟩, ?_⟩
  refine ⟨w181844.w979112 ((w866599 hL2).mono fun ω ω' h => by simp only [h]) ρ₀, ?_⟩
  rw [w560912.w064075, (w386961 hL2).v463997, mul_zero]

end w670515

variable {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem w569788 (v : v617641) (ρ₀ : ℝ≥0) (Y : ∀ φ : Φ, w889322 w (∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)))) :
    w623087 (v493246 q' v ρ₀ (v663963 (w919121 q) (v477383.w546029 (w919121 q)) (w889322.v361912 Y)))
      (v663963 (w919121 q') (v477383.w546029 (w919121 q'))
        (w889322.v361912 fun φ => v493246 (fun β : Unit × Fin (r + 1) => q' (φ, β.2)) v ρ₀ (Y φ))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨U, hU, hUX⟩ := w264918 (∀ α : Φ × Fin (r + 1), ZMod (q α)) hX.1
  have w651203 : w369767 (v908891 X U) := w250976.2 ⟨hX, hU, hUX.symm⟩
  have hV : w369767 fun o (φ : Φ) => (w919121 q' (X o) φ, w919121 q (U o) φ) :=
    v477383.w723595 (v477383.w546029 ((Equiv.prodCongr (w919121 q') (w919121 q)).trans
      (Equiv.arrowProdEquivProdArrow Φ (fun φ => ∀ β : Unit × Fin (r + 1), ZMod (q' (φ, β.2)))
        (fun φ => ∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)))).symm)) (v908891 X U) w651203
  obtain ⟨w841965, w922893⟩ := (w834876 (E := fun φ o => (w919121 q' (X o) φ, w919121 q (U o) φ))).1 hV
  have hmem := fun φ => w670515.w498728 v ρ₀ (Y φ) _ (w841965 φ)
  have hL : (v493246 q' v ρ₀ (v663963 (w919121 q) (v477383.w546029 (w919121 q)) (w889322.v361912 Y))).Y X =
      w831599 X (w667609 v ρ₀ (v663963 (w919121 q) (v477383.w546029 (w919121 q)) (w889322.v361912 Y)) (v908891 X U)) :=
    w870069 _ X U w651203
  have hR : (v663963 (w919121 q') (v477383.w546029 (w919121 q'))
        (w889322.v361912 fun φ => v493246 (fun β : Unit × Fin (r + 1) => q' (φ, β.2)) v ρ₀ (Y φ))).Y X =
      w381257 Finset.univ fun φ => w831599 (fun o => w919121 q' (X o) φ)
        (w667609 v ρ₀ (Y φ) (v908891 (fun o => w919121 q' (X o) φ) (fun o => w919121 q (U o) φ))) := by
    show w381257 _ _ = _
    exact w660159 fun φ _ => w870069 _ _ _ (w841965 φ)
  rw [hL, hR, ← w419774.w675183
    (fun φ => w667609 v ρ₀ (Y φ) (v908891 (fun o => w919121 q' (X o) φ) (fun o => w919121 q (U o) φ)))
    (fun o φ => w919121 q' (X o) φ) (fun o φ => w919121 q (U o) φ) hV
    (fun φ => ⟨w061719 v ρ₀ (Y φ) _ (w841965 φ), w079248 v ρ₀ (Y φ) _ (w841965 φ)⟩)]
  have w203289 : w704569 X (fun o (φ : Φ) => w919121 q' (X o) φ) := fun ω ω' h => (w919121 q').injective h
  have w392273 : w704569 (fun o (φ : Φ) => w919121 q' (X o) φ) X := fun ω ω' h => by simp only [h]
  rw [w542026 w203289 w392273]
  congr 1
  have hb : ∀ φ, (w381257 (Finset.range r) fun i =>
      w851296 w.A.tow058570 fun o => w242337 i (w919121 q (U o) φ)) ∈
        w816920 w.A (fun o => (w919121 q' (X o) φ, w919121 q (U o) φ)) := fun φ =>
    w670515.w642262 _ _ _ (hmem φ).2.1
  have hbc : ∀ φ, ((w381257 (Finset.range r) fun i =>
      w851296 w.A.tow058570 fun o => w242337 i (w919121 q (U o) φ)) ⊞₂
        ρ₀ • w851296 w.A.tow058570 fun o => w919121 q (U o) φ) ∈
        w816920 w.A (fun o => (w919121 q' (X o) φ, w919121 q (U o) φ)) := fun φ =>
    (w471628 w.A _).box _ (hb φ) _ (hmem φ).2.2
  have hrows : ∀ i, (w851296 w.A.tow058570 fun o => w242337 i (U o)) =
      w381257 Finset.univ fun φ => w851296 w.A.tow058570 fun o => w242337 i (w919121 q (U o) φ) := by
    intro i
    have hI : w380137 fun (φ : Φ) o => w242337 i (w919121 q (U o) φ) :=
      w908958 w922893 fun φ z => w242337 i z.2
    have w270582 : ∀ φ : Φ, Loc fun o => w242337 i (w919121 q (U o) φ) := fun φ =>
      (w841965 φ).1.comp fun z => w242337 i z.2
    have h1 : w704569 (fun ω (φ : Φ) => w242337 i (w919121 q (U ω) φ)) (fun o => w242337 i (U o)) :=
      fun ω ω' h => by
        funext φ p
        exact congrFun h (φ, p.2)
    have h2 : w704569 (fun o => w242337 i (U o)) (fun ω (φ : Φ) => w242337 i (w919121 q (U ω) φ)) :=
      fun ω ω' h => by
        funext p
        exact congrFun (congrFun h p.1) ((), p.2)
    exact ((w950493 w.A hI w270582).trans (w715882 h1 h2)).symm
  have hU' : w851296 w.A.tow058570 U =
      w381257 Finset.univ fun φ => w851296 w.A.tow058570 fun o => w919121 q (U o) φ := by
    have hI : w380137 fun (φ : Φ) o => w919121 q (U o) φ := w908958 w922893 fun φ z => z.2
    have w270582 : ∀ φ : Φ, Loc fun o => w919121 q (U o) φ := fun φ => (w841965 φ).1.comp Prod.snd
    have h1 : w704569 (fun ω (φ : Φ) => w919121 q (U ω) φ) U := fun ω ω' h => by simp only [h]
    have h2 : w704569 U (fun ω (φ : Φ) => w919121 q (U ω) φ) := fun ω ω' h => (w919121 q).injective h
    exact ((w950493 w.A hI w270582).trans (w715882 h1 h2)).symm
  calc w667609 v ρ₀ (v663963 (w919121 q) (v477383.w546029 (w919121 q)) (w889322.v361912 Y)) (v908891 X U)
      = w381257 Finset.univ (fun φ => (Y φ).Y fun o =>
            w177996 (w919121 q (U o) φ) (w927692 v (lift (w919121 q' (X o) φ)))) ⊞₂
          (w381257 (Finset.range r) (fun i => w381257 Finset.univ fun φ =>
              w851296 w.A.tow058570 fun o => w242337 i (w919121 q (U o) φ)) ⊞₂
            ρ₀ • w381257 Finset.univ fun φ => w851296 w.A.tow058570 fun o => w919121 q (U o) φ) := by
        show _ ⊞₂ (w381257 (Finset.range r) (fun i => w851296 w.A.tow058570 fun o => w242337 i (U o)) ⊞₂
          ρ₀ • w851296 w.A.tow058570 U) = _
        rw [hU', w660159 fun i _ => hrows i]
        rfl
    _ = w381257 Finset.univ (fun φ => (Y φ).Y fun o =>
            w177996 (w919121 q (U o) φ) (w927692 v (lift (w919121 q' (X o) φ)))) ⊞₂
          (w381257 Finset.univ (fun φ => w381257 (Finset.range r) fun i =>
              w851296 w.A.tow058570 fun o => w242337 i (w919121 q (U o) φ)) ⊞₂
            w381257 Finset.univ fun φ => ρ₀ • w851296 w.A.tow058570 fun o => w919121 q (U o) φ) := by
        rw [w670515.w032422 w922893 (Finset.range r)
          (fun φ i => w851296 w.A.tow058570 fun o => w242337 i (w919121 q (U o) φ)) fun φ i => (hmem φ).2.1 i,
          w670515.w024786]
    _ = w381257 Finset.univ fun φ => (Y φ).Y (fun o =>
            w177996 (w919121 q (U o) φ) (w927692 v (lift (w919121 q' (X o) φ)))) ⊞₂
          ((w381257 (Finset.range r) fun i => w851296 w.A.tow058570 fun o => w242337 i (w919121 q (U o) φ)) ⊞₂
            ρ₀ • w851296 w.A.tow058570 fun o => w919121 q (U o) φ) := by
        rw [(w734171 w.A w922893 hb fun φ => (hmem φ).2.2).2]
        exact (w734171 w.A w922893 (fun φ => (hmem φ).1) hbc).2
    _ = w381257 Finset.univ fun φ =>
          w667609 v ρ₀ (Y φ) (v908891 (fun o => w919121 q' (X o) φ) (fun o => w919121 q (U o) φ)) := rfl

end w920300.v173046

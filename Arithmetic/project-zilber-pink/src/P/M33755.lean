module

public import P.M17602
import P.M96917

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

open w903466
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, w694147 (L i)] {N : Type u}
  [w694147 N]
def w560912.w307669 (𝒰 : Ultrafilter I) (x : ∀ i, w560912 (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).v311397 A) ≤ ε
namespace w694147.v821677
variable (U : w694147.v821677 𝒰 L N)
theorem w509125 {x : ∀ i, w560912 (L i)} (h : w560912.w307669 𝒰 x) :
    w023178 fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b :=
  w859841.w040958 U h
open Classical in
def v054060 (x : ∀ i, w560912 (L i)) : w560912 N :=
  if h : w560912.w307669 𝒰 x then
    w560912.v376620 (fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b) (U.w509125 h)
  else 0
variable {x y : ∀ i, w560912 (L i)}
theorem w269943 (h : w560912.w307669 𝒰 x) (a : ℝ) :
    (U.v054060 x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  rw [v054060, dif_pos h]
private theorem w841510 (h : w560912.w307669 𝒰 x) : w859841.w317132 U x (U.v054060 x) :=
  ⟨h, U.w269943 h⟩
private theorem v999886 {z : w560912 N} (h : w859841.w317132 U x z) :
    w560912.w307669 𝒰 x ∧ U.v054060 x = z :=
  ⟨h.w615437, (U.w841510 h.w615437).v633342 h⟩
theorem w369019 (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : U.v054060 x = U.v054060 y := by
  by_cases hx : w560912.w307669 𝒰 x
  · exact (U.v999886 ((U.w841510 hx).congr h)).2.symm
  · have hy : ¬w560912.w307669 𝒰 y := fun hy => hx (w859841.w307669.congr hy (h.mono fun _ => Eq.symm))
    rw [v054060, v054060, dif_neg hx, dif_neg hy]
theorem w826453 (hx : w560912.w307669 𝒰 x) (hy : w560912.w307669 𝒰 y) :
    Tendsto (fun i => w530770 (x i) (y i)) 𝒰 (𝓝 (w530770 (U.v054060 x) (U.v054060 y))) :=
  (U.w841510 hx).w826453 (U.w841510 hy)
theorem w844922 (hx : w560912.w307669 𝒰 x) (hy : w560912.w307669 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.v054060 x) (U.v054060 y))) :=
  (U.w841510 hx).w844922 (U.w841510 hy)
theorem w795797 (hx : w560912.w307669 𝒰 x) :
    Tendsto (fun i => w225675 (x i)) 𝒰 (𝓝 (w225675 (U.v054060 x))) :=
  (U.w841510 hx).w795797
theorem w557434 (hx : w560912.w307669 𝒰 x) : Tendsto (fun i => (x i).v463997) 𝒰 (𝓝 (U.v054060 x).v463997) :=
  (U.w841510 hx).w557434
theorem _root_.w357961.w560912.w307669.v415705 (A : ℝ≥0)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x i).v311397 A = x i) : w560912.w307669 𝒰 x :=
  fun ε hε => ⟨A, h.mono fun i hi => by rw [hi, dist_self]; exact hε.le⟩
theorem _root_.w357961.w560912.w307669.v886026
    (h : ∀ ε > 0, ∃ y, w560912.w307669 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    w560912.w307669 𝒰 x :=
  w859841.w307669.v886026 h
theorem _root_.w357961.w560912.w307669.w575245 {L' : I → Type u} [∀ i, w694147 (L' i)] {x' : ∀ i, w560912 (L' i)}
    (hx : w560912.w307669 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).v008408 = (x i).v008408) : w560912.w307669 𝒰 x' :=
  w859841.w307669.w575245 hx h
theorem _root_.w357961.w560912.w307669.w439627 {μ : Measure ℝ}
    (h : ∀ᶠ i in (𝒰 : Filter I), (x i).v008408 = μ) : w560912.w307669 𝒰 x :=
  w859841.w307669.w439627 h
theorem w675445 (hx : w560912.w307669 𝒰 x) (hy : w560912.w307669 𝒰 y) :
    w560912.w307669 𝒰 (fun i => x i ⊞₂ y i) ∧ U.v054060 (fun i => x i ⊞₂ y i) = U.v054060 x ⊞₂ U.v054060 y :=
  U.v999886 ((U.w841510 hx).box (U.w841510 hy))
theorem w589713 (hx : w560912.w307669 𝒰 x) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    w560912.w307669 𝒰 (fun i => t i • x i) ∧ U.v054060 (fun i => t i • x i) = τ • U.v054060 x :=
  U.v999886 ((U.w841510 hx).smul ht)
theorem w572234 (hx : w560912.w307669 𝒰 x) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    w560912.w307669 𝒰 (fun i => (x i).v933416 (c i)) ∧
      U.v054060 (fun i => (x i).v933416 (c i)) = (U.v054060 x).v933416 γ :=
  U.v999886 ((U.w841510 hx).v933416 hc)
theorem w071204 (S : ∀ i, L i) :
    w560912.w307669 𝒰 (fun i => w560912.v777704 (S i)) ∧ U.v054060 (fun i => w560912.v777704 (S i)) = w560912.v777704 (U.cls S) :=
  U.v999886 (w859841.w317132.v777704 U S)
theorem v506958 (c : ℝ) : w560912.w307669 𝒰 (fun i => (w560912.const c : w560912 (L i))) ∧
    U.v054060 (fun _ => w560912.const c) = w560912.const c :=
  U.v999886 (w859841.w317132.const U c)
theorem w161453 (hx : w560912.w307669 𝒰 x) (A : ℝ≥0) :
    U.v054060 (fun i => (x i).v311397 A) = (U.v054060 x).v311397 A :=
  (U.v999886 ((U.w841510 hx).v311397 A)).2
theorem w337423 {L' : I → Type u} [∀ i, w694147 (L' i)] {N' : Type u} [w694147 N']
    (U' : w694147.v821677 𝒰 L' N') (f : ∀ i, L i →o L' i) (w573381 : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N') (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) (hx : w560912.w307669 𝒰 x) :
    w560912.v470658 F hV hT (U.v054060 x) = U'.v054060 fun i => w560912.v470658 (f i) (w573381 i) (ht i) (x i) :=
  (U'.v999886 ((U.w841510 hx).v470658 U' f w573381 ht F hV hT hF)).2.symm
theorem w192404 {L₀ : Type*} [w694147 L₀] (f : ∀ i, L₀ →o L i) (w573381 : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : w560912 L₀) :
    w560912.v470658 F hV hT z = U.v054060 fun i => w560912.v470658 (f i) (w573381 i) (ht i) z :=
  (U.v999886 (w859841.w317132.v074346 f w573381 ht F hV hT hF z)).2.symm
theorem w501296 (C : ℝ) (_h : ∀ i, v296260 (L i) ≤ C) : ∃ lim : (∀ i, w560912 (L i)) → w560912 N,
    ∀ x y, (∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I),
        dist (x i) ((x i).v311397 A) ≤ ε ∧ dist (y i) ((y i).v311397 A) ≤ ε) →
      w530770 (lim x) (lim y) = w973788 𝒰 (fun i => w530770 (x i) (y i)) ∧
        lim (fun i => x i ⊞₂ y i) = lim x ⊞₂ lim y ∧
      ∀ a, (lim x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  refine ⟨U.v054060, fun x y h => ?_⟩
  have hx : w560912.w307669 𝒰 x := fun ε hε => (h ε hε).imp fun _ hA => hA.mono fun _ hi => hi.1
  have hy : w560912.w307669 𝒰 y := fun ε hε => (h ε hε).imp fun _ hA => hA.mono fun _ hi => hi.2
  exact ⟨(w364654 (U.w826453 hx hy)).symm, (U.w675445 hx hy).2, U.w269943 hx⟩
end w694147.v821677

end w357961

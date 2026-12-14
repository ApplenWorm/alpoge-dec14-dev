import P.M08194

noncomputable section
namespace w439130.E.w541061
open w357961
open w357961.w560388 (w689164 w816080)

section w731238
variable {α β : Type}

theorem w669912 (g : α → β) (x y : w689164 α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl

theorem w152850 (g : α → β) (x y : w689164 α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl

theorem w923615 (g : α → β) (a : α) : (w689164.atom a).map g = w689164.atom (g a) := rfl

theorem w493265 (g : α → β) (x₀ : w689164 α) (l : List (w689164 α)) :
    (w689164.v978533 x₀ l).map g = w689164.v978533 (x₀.map g) (l.map (w689164.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (w689164.inf (y.map g)) ih

theorem w287784 (g : α → β) (x₀ : w689164 α) (l : List (w689164 α)) :
    (w689164.v350108 x₀ l).map g = w689164.v350108 (x₀.map g) (l.map (w689164.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (w689164.sup (y.map g)) ih

theorem w487245 {γ : Type} (g : α → w689164 β) (h : β → γ) (x : w689164 α) :
    (x.v011456 g).map h = x.v011456 fun a => (g a).map h :=
  w689164.w426254 _ _ _
end w731238

section w816080
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (s : w816080) {V V' : Type} [Zero V] [Zero V']
  (f : V → V') (hf : f 0 = 0)
include hf

theorem w760108 (a : G.v995607 dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.v995607 dep V') := by
  unfold G.v995607.map
  rw [ha, hf]

theorem w064609 : (G.w816080.M dep s (V := V)).map (G.v995607.map f) = G.w816080.M dep s (V := V') := by
  have w265939 : ∀ b, (G.w816080.w142726 dep s b : w689164 (G.v995607 dep V)).map (G.v995607.map f) = G.w816080.w142726 dep s b := fun b =>
    congrArg₂ w689164.inf (congrArg w689164.atom (w760108 f hf _ rfl))
      (congrArg w689164.atom (w760108 f hf _ rfl))
  unfold G.w816080.M
  generalize (Finset.univ : Finset (G.w036615 dep)).toList = L
  cases L with
  | nil => exact congrArg w689164.atom (w760108 f hf _ rfl)
  | cons b l =>
    rw [w493265, w265939, List.map_map, show (w689164.map (G.v995607.map f) ∘ G.w816080.w142726 dep s) = G.w816080.w142726 dep s from
      funext w265939]

theorem w805248 : (G.w816080.v129527 dep s (V := V)).map (G.v995607.map f) = G.w816080.v129527 dep s (V := V') := by
  unfold G.w816080.v129527
  rw [w669912, w064609 s f hf, w287784, List.map_map, w923615, w760108 f hf _ rfl]
  congr 2
  refine List.map_congr_left fun b _ => ?_
  exact congrArg w689164.atom (w760108 f hf _ rfl)

theorem w781989 {W : Type} (g : W → V) (a : w439130.w667447 ι W) :
    (G.w816080.S dep s (G.w984794 g a)).map (G.v995607.map f) = G.w816080.S dep s (G.w984794 (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.w984794, G.w816080.S]
    rw [w152850, w669912, w064609 s f hf, w805248 s f hf, w923615]
    rfl
  | c ω γ =>
    simp only [G.w984794, G.w816080.S]
    rw [w152850, w669912, w064609 s f hf, w805248 s f hf, w923615, w760108 f hf _ rfl]
    rfl
end w816080

theorem w992396 : w300915 := by
  intro T s p _ _ W ζ σ E y' h0 b x
  have hf : (fun v : w300491 T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) 0 = 0 := funext h0
  unfold G.w634623 up
  rw [w487245]
  refine congrArg (w689164.eval _) (congrArg (fun F => w689164.v011456 F x) (funext fun a => ?_))
  exact (w781989 s (fun v : w300491 T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) hf
    (fun v => ((v, b) : w300491 T)) a).symm

theorem w732879 : w695776 := by
  intro T Q J q y e p y' w143720 hV hR l
  have hy : y T.o l = 0 := by rw [hV.zero]; rfl
  have he : e T.o l = 0 := by rw [hV.small T.o w143720.zero]; rfl
  have h := hR T.o l
  rw [hy, he, pow_zero, one_mul] at h
  have h' : ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = ((0 : ℤ) : ZMod (p ^ T.n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by rw [Nat.cast_pow]; exact h)
  rw [h', Int.cast_zero]

end w439130.E.w541061

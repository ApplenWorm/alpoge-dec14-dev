module

public import P.M41338
public import P.M55099
public import P.M33384

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701

section Lattice
variable {L : Type*} [w694147 L]

def w623087 (x y : w560912 L) (c : ℝ) : Prop :=
  (∀ a, x.step a ≤ y.step (a - c)) ∧ ∀ a, y.step a ≤ x.step (a - c)

def w033884 (L : Type*) [w694147 L] : Subgroup (L ≃o L) where
  carrier := {e | ∀ a, val (e a) = val a}
  mul_mem' {e f} he hf a := (he _).trans (hf a)
  one_mem' _ := rfl
  inv_mem' {e} he a := by rw [← he (e⁻¹ a)]; exact congrArg val (e.apply_symm_apply a)

instance : MulAction (w033884 L) (w560912 L) where
  smul e x := w560912.v470658 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem w033884.w927538 (e : w033884 L) (x : w560912 L) (a : ℝ) : (e • x).step a = e.1 (x.step a) :=
  rfl
theorem w033884.w658576 (e : w033884 L) (x y : w560912 L) : e • (x ⊞₂ y) = e • x ⊞₂ e • y :=
  w560912.w464533 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top (fun a b => e.1.map_inf a b) x y
theorem w033884.w335579 (e : w033884 L) (x y : w560912 L) : w530770 (e • x) (e • y) = w530770 x y :=
  w560912.w008466 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top (fun a b => e.1.map_inf a b) x y
theorem w033884.w565864 (e : w033884 L) (S : L) : e • w560912.v777704 S = w560912.v777704 (e.1 S) :=
  w560912.w051598 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top S
theorem w033884.w990904 (e : w033884 L) {x x' y : w560912 L} (h : w560912.w746031 x x' y) :
    w560912.w746031 (e • x) (e • x') (e • y) := fun a => by
  unfold w560912.w911999
  rw [w033884.w927538, ← w033884.w565864, w033884.w335579, w033884.w335579]
  exact h a

theorem w592140 {f : L → L} (mono : Monotone f)
    (sup : ∀ A : ℝ → L, f (⨆ a, A a) = ⨆ a, f (A a))
    {x y x' y' : w560912 L} {c c' : ℝ} (h : ∀ a, f (x.step a) ≤ y.step (a - c))
    (h' : ∀ a, f (x'.step a) ≤ y'.step (a - c')) (a : ℝ) :
    f ((x ⊞₂ x').step a) ≤ (y ⊞₂ y').step (a - (c + c')) := by
  rw [w560912.w823686, w560912.w823686]
  refine le_iInf₂ fun b hb => ?_
  have hb' : b + (c + c') ∈ Set.Iio a := by simp only [Set.mem_Iio] at hb ⊢; linarith
  refine (mono (iInf₂_le _ hb')).trans ((sup _).trans_le (iSup_le fun s => ?_))
  refine (mono.map_inf_le _ _).trans (le_iSup_of_le (s - c) (inf_le_inf (h s) ((h' _).trans_eq ?_)))
  congr 1; ring

namespace w623087
variable {x y z x' y' : w560912 L} {c c' : ℝ}
theorem v419109 (x : w560912 L) (hc : 0 ≤ c) : w623087 x x c :=
  ⟨fun a => x.anti (sub_le_self a hc), fun a => x.anti (sub_le_self a hc)⟩
theorem symm (h : w623087 x y c) : w623087 y x c := And.symm h
theorem trans (h : w623087 x y c) (h' : w623087 y z c') : w623087 x z (c + c') :=
  ⟨fun a => by simpa only [sub_sub] using (h.1 a).trans (h'.1 _),
    fun a => by simpa only [sub_sub, add_comm c] using (h'.2 a).trans (h.2 _)⟩
theorem mono (h : w623087 x y c) (hc : c ≤ c') : w623087 x y c' :=
  ⟨fun a => (h.1 a).trans (y.anti (by linarith)), fun a => (h.2 a).trans (x.anti (by linarith))⟩
theorem smul (e : w033884 L) (h : w623087 x y c) : w623087 (e • x) (e • y) c :=
  ⟨fun a => e.1.monotone (h.1 a), fun a => e.1.monotone (h.2 a)⟩
theorem box (h : w623087 x y c) (h' : w623087 x' y' c') : w623087 (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  ⟨w592140 (f := id) monotone_id (fun _ => rfl) h.1 h'.1,
    w592140 (f := id) monotone_id (fun _ => rfl) h.2 h'.2⟩
theorem v193183 {z' : w560912 L} (hz : w560912.w880964 z z') (hx : w560912.w746031 z z' x) (hy : w560912.w746031 z z' y)
    (h : w623087 (x ⊞₂ z) (y ⊞₂ z) c) : w623087 x y c := by
  have := h.box (v419109 z' le_rfl)
  rwa [hz.w527326 hx, hz.w527326 hy, add_zero] at this
end w623087

def w249114 (p : ℕ) {ι : Type} (x y : ℕ → ι → w560912 L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, w623087 (x D i) (y D i) (c / (p : ℝ) ^ D)

namespace w249114
variable {p : ℕ} {ι ι' : Type} {x y z x' y' : ℕ → ι → w560912 L}
theorem v419109 (x : ℕ → ι → w560912 L) : w249114 p x x :=
  ⟨0, .of_forall fun D i => w623087.v419109 _ (zero_div _).ge⟩
theorem v712382 (h : ∀ D i, x D i = y D i) : w249114 p x y :=
  ⟨0, .of_forall fun D i => by rw [h D i]; exact w623087.v419109 _ (zero_div _).ge⟩
theorem symm (h : w249114 p x y) : w249114 p y x :=
  h.imp fun _ hc => hc.mono fun _ h i => (h i).symm
theorem trans (h : w249114 p x y) (h' : w249114 p y z) : w249114 p x z :=
  let ⟨c, hc⟩ := h; let ⟨c', hc'⟩ := h'
  ⟨c + c', (hc.and hc').mono fun D h i => by rw [add_div]; exact (h.1 i).trans (h.2 i)⟩
theorem smul (e : ℕ → ι → w033884 L) (h : w249114 p x y) :
    w249114 p (fun D i => e D i • x D i) fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D h i => (h i).smul (e D i)
theorem box (h : w249114 p x y) (h' : w249114 p x' y') :
    w249114 p (fun D i => x D i ⊞₂ x' D i) fun D i => y D i ⊞₂ y' D i :=
  let ⟨c, hc⟩ := h; let ⟨c', hc'⟩ := h'
  ⟨c + c', (hc.and hc').mono fun D h i => by rw [add_div]; exact (h.1 i).box (h.2 i)⟩
theorem comp (h : w249114 p x y) (f : ℕ → ι' → ι) :
    w249114 p (fun D i => x D (f D i)) fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D h i => h (f D i)
theorem w932081 {J : Type} [Finite J] (f : ι → J)
    (h : ∀ j, w249114 p (fun D (i : {i // f i = j}) => x D i) fun D i => y D i) : w249114 p x y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, (eventually_all.2 hc).mono fun D h i =>
    (h (f i) ⟨i, rfl⟩).mono (by gcongr; exact hC ⟨f i, rfl⟩)⟩
theorem v193183 {z z' : w560912 L} (hz : w560912.w880964 z z') (hx : ∀ D i, w560912.w746031 z z' (x D i))
    (hy : ∀ D i, w560912.w746031 z z' (y D i))
    (h : w249114 p (fun D i => x D i ⊞₂ z) fun D i => y D i ⊞₂ z) : w249114 p x y :=
  h.imp fun _ hc => hc.mono fun D h i => w623087.v193183 hz (hx D i) (hy D i) (h i)
end w249114
end Lattice

variable {K : Type} [Field K] {M M' : w322504.{0} K}

abbrev v879065 (M : w322504.{0} K) := M.tov747052.w775052

def w633124 (φ : v879065 M) (x y : M.F) (c : ℝ) : Prop := ∀ a, (x.step a).v945542 φ ≤ y.step (a - c)

def w287216 : (v879065 M)ˣ →* w033884 (M.Sub Unit) where
  toFun u := ⟨{ toFun := v747052.Sub.v945542 u.1, invFun := v747052.Sub.v945542 u⁻¹.1
                left_inv := v747052.Sub.w508141 u, right_inv := v747052.Sub.w412393 u
                map_rel_iff' := fun {a b} => ⟨fun h => (v747052.Sub.w508141 u a).ge.trans
                  ((v747052.Sub.w316784 u⁻¹.1 h).trans (v747052.Sub.w508141 u b).le),
                  v747052.Sub.w316784 _⟩ },
    w221558 u⟩
  map_one' := Subtype.ext (OrderIso.ext (funext v747052.Sub.w830938))
  map_mul' u v := Subtype.ext (OrderIso.ext (funext (v747052.Sub.w135733 u.1 v.1)))
theorem w769543 (u : (v879065 M)ˣ) (x : M.F) (a : ℝ) :
    (w287216 u • x).step a = (x.step a).v945542 u.1 := rfl

section w696799
variable {G : Type} [Group G] (b : w322504.w696799 G M)
theorem w088339 (g : G) (S : M.Sub Unit) :
    (b.hom g⁻¹).app Unit ((b.hom g).app Unit S) = S := by
  rw [← b.mul, inv_mul_cancel, b.one]
def w886527 : G →* w033884 (M.Sub Unit) where
  toFun g := ⟨{ toFun := (b.hom g).app Unit, invFun := (b.hom g⁻¹).app Unit
                left_inv := w088339 b g,
                right_inv := fun S => by rw [← b.mul, mul_inv_cancel, b.one]
                map_rel_iff' := (b.w880008 g).v171196 }, b.w553964 g Unit⟩
  map_one' := Subtype.ext (OrderIso.ext (funext (b.one Unit)))
  map_mul' g h := Subtype.ext (OrderIso.ext (funext (b.mul g h Unit)))
end w696799

def w520144 (Φ : M.tov747052.Hom M'.tov747052) : v879065 M →ₐ[K] v879065 M' := Φ.w389041.choose
theorem w147806 (Φ : M.tov747052.Hom M'.tov747052) (φ : v879065 M) (S : M.Sub Unit) :
    Φ.app Unit (S.v945542 φ) = (Φ.app Unit S).v945542 (w520144 Φ φ) :=
  Φ.w389041.choose_spec.2.1 φ Unit S
abbrev w169362 {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ) (x : M.F) : M'.F :=
  w322504.w842033 Φ (h Unit) x
theorem w465441 {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ) (x : M.F) (a : ℝ) :
    (w169362 h x).step a = Φ.app Unit (x.step a) := rfl
theorem w166058 {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ) (u : (v879065 M)ˣ) (x : M.F) :
    w169362 h (w287216 u • x) = w287216 (Units.map (w520144 Φ).toMonoidHom u) • w169362 h x :=
  w560912.ext (funext fun a => w147806 Φ u.1 (x.step a))
theorem w088271 {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ) {x y : M.F} {c : ℝ} :
    w623087 (w169362 h x) (w169362 h y) c ↔ w623087 x y c := by
  simp only [w623087, w465441, h.v171196]
theorem w232054 {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ) {φ : v879065 M} {x y : M.F}
    {c : ℝ} : w633124 (w520144 Φ φ) (w169362 h x) (w169362 h y) c ↔ w633124 φ x y c := by
  simp only [w633124, w465441, ← w147806, h.v171196]
theorem w644171 {G : Type} [Group G] (b : w322504.w696799 G M) (g : G) (u : (v879065 M)ˣ) :
    w886527 b g * w287216 u = w287216 (Units.map (w520144 (b.hom g)).toMonoidHom u) * w886527 b g :=
  Subtype.ext (OrderIso.ext (funext fun S => w147806 (b.hom g) u.1 S))

namespace w633124
variable {φ ψ : v879065 M} {x y z x' y' : M.F} {c c' : ℝ}
theorem mono (h : w633124 φ x y c) (hc : c ≤ c') : w633124 φ x y c' :=
  fun a => (h a).trans (y.anti (by linarith))
theorem w480367 (h : ∀ a, Stab φ (x.step a)) : w633124 φ x x 0 := fun a => by
  rw [sub_zero]; exact h a
theorem mul (h : w633124 φ y z c) (h' : w633124 ψ x y c') : w633124 (φ * ψ) x z (c + c') := fun a => by
  rw [v747052.Sub.w135733, show a - (c + c') = a - c' - c by ring]
  exact (v747052.Sub.w316784 φ (h' a)).trans (h _)
theorem v665726 : w633124 0 x y c := fun _ => (v747052.Sub.w661116 _).trans_le bot_le
theorem add (h : w633124 φ x y c) (h' : w633124 ψ x y c) : w633124 (φ + ψ) x y c :=
  fun a => (v747052.Sub.w588601 φ ψ _).trans (sup_le (h a) (h' a))
theorem smul (a : K) (h : w633124 φ x y c) : w633124 (a • φ) x y c :=
  fun t => (v747052.Sub.w245241 a φ _).trans (h t)
theorem box (h : w633124 φ x y c) (h' : w633124 φ x' y' c') :
    w633124 φ (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  w592140 (f := fun S => v747052.Sub.v945542 φ S) (fun _ _ => v747052.Sub.w316784 φ)
    (fun A => w322504.w989222 φ A) h h'
theorem w442605 (h : w633124 φ y z c) (h' : w623087 x y c') : w633124 φ x z (c + c') := fun a => by
  rw [show a - (c + c') = a - c' - c by ring]
  exact (v747052.Sub.w316784 φ (h'.1 a)).trans (h _)
theorem w397566 (h : w633124 φ x y c) (h' : w623087 y z c') : w633124 φ x z (c + c') := fun a => by
  rw [← sub_sub]; exact (h a).trans (h'.1 _)
theorem conj (h : w633124 φ x y c) {u : (v879065 M)ˣ} (hu : Commute φ u.1) :
    w633124 φ (w287216 u • x) (w287216 u • y) c := fun a => by
  rw [w769543, w769543, ← v747052.Sub.w135733, hu.eq, v747052.Sub.w135733]
  exact v747052.Sub.w316784 _ (h a)
theorem v193183 {z' : M.F} (hz : w560912.w880964 z z') (hx : w560912.w746031 z z' x) (hy : w560912.w746031 z z' y)
    (hφ : ∀ a, Stab φ (z'.step a)) (h : w633124 φ (x ⊞₂ z) (y ⊞₂ z) c) : w633124 φ x y c := by
  have := h.box (w480367 hφ)
  rwa [hz.w527326 hx, hz.w527326 hy, add_zero] at this
end w633124
theorem w117696 {u : (v879065 M)ˣ} {x y : M.F} {c : ℝ} :
    w623087 (w287216 u • x) y c ↔ w633124 u.1 x y c ∧ w633124 u⁻¹.1 y x c :=
  and_congr Iff.rfl (forall_congr' fun _ => ((w287216 u).1.symm_apply_le).symm)

end w357961.w560388

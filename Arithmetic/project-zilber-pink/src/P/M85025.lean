import P.M34877
import P.M44305
import P.M73714
import P.M64325
import P.M64916
import P.M50068

set_option autoImplicit false
noncomputable section
namespace w837530.w736679
open Matrix w581521 w175273 Set MvPolynomial
open w228282.v542856 (w042137 w418514 w906773 w185545 w756166)
open w399838.B.w226393 (v024928 v939934)
open w299695 (w981314 w042895 Le w938564)
open w056784.A (w281881 w767070 w145985 w219224)
open w810138.F (w357546)

section
variable {P κ : Type} {X Y : Set P} {θ : P → κ → ℂ} {b : ℕ}
theorem w666083 (h : w981314 X θ univ b Y) : w810138.F.v556251 X (w357546 θ) Y := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨(fun P τ => eval (θ τ) P) '' 𝒢, image_subset_iff.2 fun P m => let ⟨⟨k, _, u⟩, v⟩ := a P m; ⟨k, P, u, v, rfl⟩,
    Set.ext fun σ => and_congr_right fun _ => by rw [forall_mem_image]⟩
theorem w079268 (no : w810138.F.w937705 X (w357546 θ)) (h : w810138.F.v556251 X (w357546 θ) Y) : ∃ b, w981314 X θ univ b Y := by
  obtain ⟨Z, ⟨⟨b, c⟩, l⟩, m⟩ := no.wf {Z | (∃ b, w981314 X θ univ b Z) ∧ Y ⊆ Z} ⟨X, ⟨0, ∅, by simp, by simp⟩, w042137 h⟩
    fun Z z => z.1.elim fun _ => w666083
  refine ⟨b, (l.antisymm fun σ u => by_contra fun n => ?_) ▸ c⟩
  obtain ⟨_, ⟨e, Q, p, q, rfl⟩, w, v⟩ := w756166 h (w042137 (w666083 c) u) n
  have k : w981314 X θ univ (max b e) {τ ∈ X | ∀ P ∈ ({Q} : Set _), eval (θ τ) P = 0} :=
    ⟨{Q}, by rintro _ rfl; exact ⟨⟨e, le_max_right b e, p⟩, q⟩, rfl⟩
  exact v ((m ⟨⟨_, w767070 (w281881 c (le_max_left b e)) k⟩, fun x y => ⟨l y, w042137 h y, by rintro _ rfl; exact w x y⟩⟩
    inter_subset_left u).2.2 Q rfl)
end

variable {n δ : ℕ} {D : w194980 n} {μ₀ μ μ' : w295602 n ℂ} {Γ : Subgroup (w473129 n)} {V : Set (w295602 n ℂ)}
theorem w413230 : Eqv D.v906890 Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ :=
  ⟨fun ⟨γ, u, s, v, e⟩ => ⟨γ, u, by
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (forall_mem_image.2 fun x v => by
      rw [show x = 0 from v]; exact funext fun _ => Rat.cast_zero) v, w581521.L.w611040, add_zero, mul_one] at e⟩,
    fun ⟨_, u, e⟩ => e ▸ w175273.v568754.v048702 u μ⟩
theorem w073333 {F} (h : F ∈ w175273.w382262 D μ₀ Γ) : ∃ δ, F ∈ w281062 D μ₀ Γ δ :=
  let ⟨k, s, f, a, b⟩ := h
  ⟨k + ∑ χ ∈ s, ∑ i, ((χ i).num.natAbs + (χ i).den), k, Nat.le_add_right _ _, s, f, fun χ u => ⟨fun i => by
    have := (Finset.single_le_sum (f := fun i => (χ i).num.natAbs + (χ i).den) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun χ : w295602 n ℚ => ∑ i, ((χ i).num.natAbs + (χ i).den)) (fun _ _ => Nat.zero_le _) u)
    exact ⟨le_add_left (le_of_add_le_left this), le_add_left (le_of_add_le_right this)⟩, a χ u⟩, b⟩
theorem w672707 (h : v468098 D μ₀ Γ δ V) : w810138.F.v556251 (w175273.v202846 D μ₀) (w175273.w382262 D μ₀ Γ) V := h.imp fun _ u =>
  ⟨fun _ v => let ⟨k, _, s, f, a, b⟩ := u.1 v; ⟨k, s, f, fun χ u => (a χ u).2, b⟩, u.2⟩
theorem w504903 : w175273.v232593 D μ₀ ⊤ = w175273.v202846 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => w581521.L.w395428.2 fun _ => trivial
theorem w204465 {P κ : Type} {X : Set P} {Θ : P → κ → ℂ} {σ : w295602 n ℂ → P} {W W'} (s : W ⊆ W') : v609327 X Θ σ W ⊆ v609327 X Θ σ W' :=
  fun _ ⟨t, x, u, q⟩ => ⟨t, x, s u, q⟩

theorem w813419 (fx : w299695.w409063) (w603763 : w594480) : w164303 := by
  intro n D μ₀ p Γ P κ _ X Θ 𝒯 w060384 σ b c c' a w457948 s0 mp w128421 w091031 _ le w807418 up w312980
  have no := (fx.w602140 _ _ _ _ _ w457948).1
  have hl := fun W h => (((w603763 _ D.v906890 μ₀ p Γ a).1 W).1 h).2
  have key : ∀ W ⊆ w175273.v202846 D.v906890 μ₀, w228282.v954721 (Eqv D.v906890 Γ) W ⊆ W → v024928 (w175273.v202846 D.v906890 μ₀) σ (v609327 X Θ σ W) = W := fun W s h =>
    Subset.antisymm (fun x ⟨u, _, y, v, q⟩ => h ⟨y, v, w413230.2 ((mp.sep y (s v) x u).1 q)⟩)
      fun x u => ⟨s u, mp.mem (s u), x, u, w906773 _⟩
  have w983981 := fun W h => key W (w042137 h) (hl W h).le
  have w766565 : v468098 D.v906890 μ₀ Γ 0 (w175273.v202846 D.v906890 μ₀) := ⟨∅, empty_subset _, by simp⟩
  have sp : ∀ S, w175273.w733592 D.v906890 μ₀ Γ S → S ⊆ w175273.v202846 D.v906890 μ₀ ∧ v024928 (w175273.v202846 D.v906890 μ₀) σ (v609327 X Θ σ S) = S := by
    rintro _ ⟨U, -, -, -, rfl⟩
    have s : w228282.v954721 (Eqv D.v906890 Γ) (w175273.v232593 D.v906890 μ₀ U) ⊆ w175273.v202846 D.v906890 μ₀ := fun x ⟨y, v, q⟩ => (hl _ (w672707 w766565)).le ⟨y, v.1, q⟩
    refine ⟨s, key _ s fun x ⟨y, ⟨z, v, q⟩, q'⟩ => ⟨z, v, ?_⟩⟩
    obtain ⟨γ, u, rfl⟩ := w413230.1 q
    obtain ⟨γ', u', rfl⟩ := w413230.1 q'
    exact w413230.2 ⟨γ' * γ, mul_mem u' u, (w175273.v568754.w452023 _ _ _).symm⟩
  have sc : ∀ Y, w810138.F.v556251 (w175273.v202846 D.v906890 μ₀) (w175273.w382262 D.v906890 μ₀ Γ) Y → w810138.F.v556251 X (w357546 Θ) (v609327 X Θ σ Y) := fun Y y =>
    w185545 (fun _ h => h.1) fun q u n => by
      by_cases s : q ∈ v609327 X Θ σ (w175273.v202846 D.v906890 μ₀)
      · obtain ⟨-, x, v, w⟩ := s
        obtain ⟨F, f, f1, f2⟩ := w756166 y v fun h => n ⟨u, x, h, w⟩
        obtain ⟨δ, f'⟩ := w073333 f
        have k : v468098 D.v906890 μ₀ Γ δ _ := ⟨{F}, singleton_subset_iff.2 f', rfl⟩
        have c := w666083 (w807418 _ _ k)
        have o : Y ⊆ {p ∈ w175273.v202846 D.v906890 μ₀ | ∀ f ∈ ({F} : Set _), f p = 0} := fun z i => ⟨w042137 y i, by rintro _ rfl; exact f1 z i⟩
        exact (w756166 c u fun h => f2 (((w983981 _ (w672707 k)).le ⟨v, (w418514 c (mp.mem v) u w).1 h⟩).2 F rfl)).imp fun G g =>
          ⟨g.1, fun t h => g.2.1 t (w204465 o h), g.2.2⟩
      · exact (w756166 (w666083 (w807418 _ _ w766565)) u s).imp fun G g => ⟨g.1, fun t h => g.2.1 t (w204465 (w042137 y) h), g.2.2⟩
  have w080424 : ∀ Z, w810138.F.v556251 X (w357546 Θ) Z → ∃ δ, v468098 D.v906890 μ₀ Γ δ (v024928 (w175273.v202846 D.v906890 μ₀) σ Z) := fun Z z =>
    (w079268 no z).elim fun _ k => ⟨_, up _ _ k⟩
  refine fun V v => ⟨w983981 V v ▸ w080424 _ (sc V v), fun δ k => ?_⟩
  obtain ⟨f1, f2, w207706⟩ := w312980 _ _ (w807418 _ _ k)
  have i := v939934 (X := w175273.v202846 D.v906890 μ₀) (τ := σ) (w056596 := w810138.F.v556251 (w175273.v202846 D.v906890 μ₀) (w175273.w382262 D.v906890 μ₀ Γ))
    (w467740 := w175273.w733592 D.v906890 μ₀ Γ) (w389703 := w810138.F.v556251 X (w357546 Θ)) (w009807 := w060384) (S := v609327 X Θ σ (w175273.v202846 D.v906890 μ₀))
    (fun Z z => (w080424 Z z).elim fun _ => w672707) (fun Y y => ⟨_, sc Y y, w204465 (w042137 y), w983981 Y y⟩)
    (fun Z Z' z z' s h q u => let ⟨t, x, v, w⟩ := s u
      (w418514 z' (mp.mem v) t w).2 (h ⟨v, (w418514 z (mp.mem v) t w).1 u⟩).2) no.empty no.union
    (fun Y => ⟨fun y => ⟨_, mp.w573453.1 Y y, w204465 (sp Y y).1, (sp Y y).2.symm⟩, fun ⟨T, t1, t2, e⟩ => by
      obtain ⟨S, s, rfl⟩ := mp.w573453.2 T t2 t1
      rwa [e, (sp S s).2]⟩)
    (mp.w573453.1 _ ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, w504903.ge (mem_connectedComponentIn p)⟩, by rw [w504903, hl _ (w672707 w766565)]⟩)
    (fun T t => (s0.1 T t).1) s0.2 (fx.w398042 _ _ _ no).2.2.2.1 (sc V v) (w204465 (w042137 v))
  rw [w983981 V v] at i
  have w279451 : 65536 ≤ c' (c δ) + b := le_add_left w128421
  have h : Fintype.card κ ≤ c' (c δ) + b := le_add_left w091031
  have nb : (c' (c δ) + b + 2) ^ w219224 (Fintype.card κ) ≤ w399838.A 1 (c' (c δ) + b) := (w938564 w279451 (Le.pow (Le.add (Le.v570375 le_rfl) Le.v952775)
    (Le.mul (Le.pow Le.v952775 (Le.mul (Le.add (Le.v570375 h) Le.v952775) (Le.add (Le.v570375 h) Le.v952775))) (Le.pow (Le.add (Le.v570375 h) Le.v952775)
      Le.v952775)))).trans (w978724 (by omega) (by omega))
  refine ⟨(f1.image _).subset i, (ncard_le_ncard i (f1.image _)).trans ((ncard_image_le f1).trans (f2.trans
    (((Nat.le_add_right _ b).trans (lt_ack_right 6 _).le).trans (le _)))), fun Y y => ?_⟩
  obtain ⟨W, u, rfl⟩ := i y
  exact ⟨_, up _ W (w281881 (w145985 fx w457948 u.1 (by omega) (w056784.A.w992178.mono (w207706 W u) (by omega))) nb), ⟨y.1, subset_rfl⟩, fun _ v _ => v.2⟩
end w837530.w736679

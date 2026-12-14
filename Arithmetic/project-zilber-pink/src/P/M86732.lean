import P.M64916
import P.M15673
import P.M50068

set_option autoImplicit false
noncomputable section
namespace w175273.v568754
open Matrix w581521 Set w228282.v542856
open w892357 hiding up
open w810138.F (w357546)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w499190 {P Q : ℕ → Prop} (h : w810138.w143928 P) (k : w810138.w143928 Q) : w810138.w143928 fun M => P M ∧ Q M :=
  let ⟨a, a0, h⟩ := h; let ⟨b, w277002, k⟩ := k
  ⟨a * b, mul_pos a0 w277002, fun M m d => ⟨h M m (dvd_of_mul_right_dvd d), k M m (dvd_of_mul_left_dvd d)⟩⟩
theorem v512875 (n1 : w810138.F.w966260) (w570428 : w810138.F.v461021) (w705934 : w810138.F.w537396) (w595371 : w810138.F.w738794) (tr : w228282.w925875) (mu : w228282.w559053) : w017304 := by
  rintro - - l1 w579066 emb w377185 aut w603763 grp w131841 w095070 w573453 w024099 mod alg ⟨S, zp⟩ n D μ₀ Γ p a
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := w499190 (w499190 (w499190 (w579066 g) (grp n D μ₀ p g r B 𝔲 e)) (w499190 (w131841 g) (w095070 g)))
    (w499190 (w499190 (w499190 (w024099 S g) (mod g)) (w499190 (alg g) (zp g))) (mu g))
  have w894543 := dvd_mul_right 3 M
  obtain ⟨⟨⟨w579066, Γ₀, gp⟩, w131841, w095070⟩, ⟨⟨w024099, mod⟩, alg, zp⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.w419095.1
  have bs := ((S.C B.D).base _ (mul_pos three_pos M0) w894543).1
  have gen := (w579066 r 𝔲 𝒟 w894543 B _ _ _ bs).2
  replace w131841 := w131841 r 𝔲 𝒟 w894543 B _ _ _ bs n D μ₀ e Γ₀ p gp
  replace w095070 := w095070 r 𝔲 𝒟 w894543 B _ _ _ bs n D μ₀ e Γ₀ p gp
  obtain ⟨_, -, w024099⟩ := w024099 r 𝔲 𝒟 w894543 B
  obtain ⟨⟨𝒯, w457948⟩, par⟩ := mod r 𝔲 𝒟 w894543 B _ _ _ bs
  replace alg := alg r 𝔲 𝒟 w894543 B _ _ _ bs
  replace zp := zp r 𝔲 𝒟 w894543 B
  beta_reduce at w131841 w095070 alg zp
  generalize w228768 𝒟.θ ((S.C B.D).θ (3 * M)) = θ at gen w131841 w095070 w024099 w457948 par alg zp
  clear w579066 mod mu bs h
  obtain ⟨l1, w079641⟩ := l1 g r B
  replace l1 := l1 𝔲 e.w419095.1
  obtain ⟨d1, d2, d3, w485701⟩ := w377185 n D μ₀ p g r B 𝔲 e
  have no := (w595371 _ _ _ _ _ w457948).1
  have m : ∀ μ ∈ v202846 D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  have w855738 : ∀ μ ∈ v202846 D μ₀, ∀ μ' ∈ v202846 D μ₀, w810138.w478944 (θ (e.σ μ)) (θ (e.σ μ')) ↔ Eqv D Γ₀ μ μ' := fun μ u μ' v =>
    (par _ (m μ u) _ (m μ' v)).trans (gp.2.2 μ u μ' v).2
  have w766565 : ∀ 𝓕, w810138.F.v556251 (v202846 D μ₀) 𝓕 (v202846 D μ₀) := fun _ => ⟨∅, empty_subset _, by simp⟩
  have hl := fun W h => (((w603763 _ D μ₀ p Γ₀ gp.1).1 W).1 h).2
  have cl : ∀ W, w810138.F.v556251 (v202846 D μ₀) (w357546 fun μ => θ (e.σ μ)) W → w810138.F.v556251 (v202846 D μ₀) (w382262 D μ₀ Γ₀) W := fun W c =>
    ((w603763 _ D μ₀ p Γ₀ gp.1).1 W).2 ⟨w131841 W c, Subset.antisymm (fun y ⟨x, u, q⟩ =>
      have v := (hl _ (w766565 _)).le ⟨x, w042137 c u, q⟩
      (w418514 c (w042137 c u) v ((w855738 _ (w042137 c u) _ v).2 q)).2 u) fun x u => ⟨x, u, w056879 x⟩⟩
  have ul : ∀ {W Z}, W ⊆ v202846 D μ₀ → w810138.F.v556251 (B.X r) (w357546 θ) Z → (∀ x ∈ W, e.σ x ∈ Z) → up (B.X r) θ e.σ W ⊆ Z :=
    fun s c h T ⟨t, x, u, q⟩ => (w418514 c (m x (s u)) t q).2 (h x u)
  have w204465 : ∀ {W W'}, W ⊆ W' → up (B.X r) θ e.σ W ⊆ up (B.X r) θ e.σ W' := fun s T ⟨t, x, u, q⟩ => ⟨t, x, s u, q⟩
  have w425992 : ∀ U, w329807 D U → ∀ μ ∈ v232593 D μ₀ U, up (B.X r) θ e.σ (v232593 D μ₀ U) = w059429 (3 * M) (v460018 (e.w573261 U) (e.σ μ)) := fun U u μ v => by
    obtain ⟨w456038, w475049, w303567⟩ := d3 U u.1 μ v
    have c := (w024099.sub _ ⟨_, _, w456038, w475049 u.2, rfl⟩).1.1
    refine Subset.antisymm (ul (fun _ x => x.1) c fun x t => w884074 (w303567.ge ⟨x, t, rfl⟩)) fun T t => ?_
    obtain ⟨γ, b, δ, b', _, z, q⟩ := id t
    obtain ⟨x, y, rfl⟩ := w303567.le z
    exact ⟨w042137 c t, x, y, (par _ (m x y.1) _ (w042137 c t)).2 ⟨γ, b, δ, b', _, ((w079641 _ _).2 (l1 _ (m x y.1)).2.1).1, q⟩⟩
  have sU : ∀ U, w329807 D U → (v232593 D μ₀ U).Nonempty → w060384 (3 * M) 𝔲 (up (B.X r) θ e.σ (v232593 D μ₀ U)) := fun U u ⟨μ, v⟩ =>
    ⟨_, _, (d3 U u.1 μ v).1, (d3 U u.1 μ v).2.1 u.2, w425992 U u μ v⟩
  have w504903 : v232593 D μ₀ ⊤ = v202846 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => w581521.L.w395428.2 fun _ => trivial
  have w605006 : w329807 D ⊤ := ⟨fun _ _ _ _ => trivial, le_top⟩
  have m0 : μ₀ ∈ v232593 D μ₀ ⊤ := w504903.ge (mem_connectedComponentIn p)
  have sY := w504903 ▸ sU ⊤ w605006 ⟨_, m0⟩
  have w916319 := fun {W} c => w594651 (w024099.sub _ sY).1.1 (w095070 W c)
  have mu := fun {W} c {x} => w744000 m (w095070 W c) (p := x)
  have w141970 : ∀ W, w810138.F.v556251 (v202846 D μ₀) (w382262 D μ₀ Γ₀) W → {x ∈ v202846 D μ₀ | e.σ x ∈ up (B.X r) θ e.σ W} = W := fun W c =>
    Set.ext fun x => ⟨fun h => (mu c h.1).1 h.2, fun h => ⟨w042137 c h, (mu c (w042137 c h)).2 h⟩⟩
  have := @w361913
  have : Countable (w810138.v460876 (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have : Countable (w810138.Lie (g + r)) := (Function.Surjective.countable (f := fun s : Finset (w810138.v460876 (g + r) ℚ) =>
    LieSubalgebra.lieSpan ℚ _ (Submodule.span ℚ (s : Set (w810138.v460876 (g + r) ℚ)))) fun U => (IsNoetherian.noetherian U.toSubmodule).imp
      fun s h => by simp only [h]; exact U.lieSpan_eq)
  obtain ⟨w087246, -, w358612, w862949⟩ := tr _ _ _ (w382262 D μ₀ Γ₀) (w733592 D μ₀ Γ₀) _ _ _ (up (B.X r) θ e.σ) no
    (v805736.w446365.v540313 (w060384 := w060384 (3 * M) 𝔲) (fun V v 𝒵 => gen V 𝒵 v) ((countable_range fun l : B.L r => w059429 (3 * M) {z | w668408 l z}).mono (by
      rintro _ ⟨l, x, h, -, rfl⟩; exact ⟨l, congrArg _ (Set.ext ((w079641 l x).1 h).2).symm⟩)) (fun S h => (w024099.sub S h).1) fun x u => ⟨_, w024099.least x u⟩)
    ⟨⊤, w605006.1, le_top, ⟨_, m0⟩, by rw [w504903, hl _ (w766565 _)]⟩
    (fun W W₁ => by ext T; simp only [w228282.v542856.up, mem_union, mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [w228282.v542856.up]) ⟨fun W c => ⟨w916319 c, w204465 (w042137 c)⟩, fun W c W₁ c₁ e => by rw [← w141970 W c, e, w141970 W₁ c₁],
      fun W' c => ⟨_, cl _ (v105279 m c.1), v467137 m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := cl _ (v105279 m (no.union _ _ (w916319 c) (w916319 c₁)))
      simp only [mem_union, and_or_left, ofPred_or] at this
      rwa [w141970 W c, w141970 W₁ c₁] at this)
    (by simpa using cl _ (v105279 m no.empty)) fun Z => ⟨fun h => ⟨(w573453 _ D μ₀ p Γ₀ Z gp.1 h).1, by
      have c := w042137 (w573453 _ D μ₀ p Γ₀ Z gp.1 h).1
      obtain ⟨U, u, u', t, rfl⟩ := h
      have s := sU U ⟨u, u'⟩ t
      rwa [Subset.antisymm (ul c (w024099.sub _ s).1.1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (w855738 _ q.1.1 _ (c v)).2 q.2⟩)
        (w204465 fun x v => ⟨x, v, w056879 x⟩)]⟩, fun ⟨c, s⟩ => by
      obtain ⟨_, ⟨U, ⟨u, t, l⟩, rfl⟩, q⟩ := gen _ ((fun U => up (B.X r) θ e.σ (v232593 D μ₀ U)) ''
        {U | w329807 D U ∧ (v232593 D μ₀ U).Nonempty ∧ v232593 D μ₀ U ⊆ Z}) (w024099.sub _ s).1 ((to_countable _).image _)
        (forall_mem_image.2 fun U u => (w024099.sub _ (sU U u.1 u.2.1)).1.1) fun T ⟨t, x, v, q⟩ => by
          have w := l1 _ (m x (w042137 c v))
          obtain ⟨U, u, u', k⟩ := w485701 _ x (w042137 c v) w.1 le_sup_right
          have i := k.ge ⟨w042137 c v, (((w079641 _ _).1 w.1).2 _).2 w.1⟩
          exact ⟨_, ⟨U, ⟨⟨u, u'⟩, ⟨x, i⟩, fun y z => (mu c z.1).1 ((w024099.least _ (m x (w042137 c v))).2 ⟨s, (mu c (w042137 c v)).2 v⟩
            (w884074 (k.le z).2))⟩, rfl⟩, t, x, i, q⟩
      exact ⟨U, u.1, u.2, t, Subset.antisymm (fun x v => (q ((mu c (w042137 c v)).2 v)).2.imp fun y z => ⟨z.1, (w855738 _ z.1.1 _ (w042137 c v)).1 z.2⟩)
        fun x ⟨y, z, w⟩ => (hl _ c).le ⟨y, l z, w⟩⟩⟩
  refine fin aut w603763 p n1 w570428 w705934 w573453 gp.1 a w087246 (fun V v 𝒵 w617143 w020316 u => ?_) (w862949 fun V v _ => zp V v) ?_
  · obtain ⟨_, ⟨Z, z, rfl⟩, q⟩ := gen _ (up (B.X r) θ e.σ '' 𝒵) ⟨w916319 v.1, v.2.1.elim fun x t => ⟨_, (mu v.1 (w042137 v.1 t)).2 t⟩,
      fun Y Y' y y' s => (v.2.2 _ _ (cl _ (v105279 m y)) (cl _ (v105279 m y')) fun x t => (s ((mu v.1 (w042137 v.1 t)).2 t)).imp
        (And.intro (w042137 v.1 t)) (And.intro (w042137 v.1 t))).imp (fun h => ul (w042137 v.1) y fun x t => (h t).2)
        fun h => ul (w042137 v.1) y' fun x t => (h t).2⟩ (w617143.image _) (forall_mem_image.2 fun Z z => w916319 (w020316 Z z))
      fun T ⟨t, x, w, q⟩ => let ⟨Z, z, i⟩ := u w; ⟨_, ⟨Z, z, rfl⟩, t, x, i, q⟩
    exact ⟨Z, z, fun x t => (mu (w020316 Z z) (w042137 v.1 t)).1 (q ((mu v.1 (w042137 v.1 t)).2 t))⟩
  · have := (alg _ _ ((w079641 _ _).1 (d3 ⊤ w605006.1 _ m0).1).1 ((d3 ⊤ w605006.1 _ m0).2.1 le_top)).2
    rw [← w425992 ⊤ w605006 _ m0, w504903, d1, d2] at this
    rw [w358612, ← this, Nat.add_sub_cancel]
    exact ((n1 _ _ _ no).2.2.2.2 _ (w024099.sub _ sY).1).1
theorem w663145 (a : w481439) : w017304 := v512875 a.G.f.w398042 a.G.f.w146935 a.G.f.w816270 a.G.f.w602140 a.k.w705197 a.b.w866508

end w175273.v568754

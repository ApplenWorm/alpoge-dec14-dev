import P.M99085
import P.M74762

set_option autoImplicit false
noncomputable section
namespace w581521.v405338
open Matrix Set w581521.v568754 w581521.w234091 w581521.w234091.w544874
open v805736.w446365 (w844588 w253824)
variable {D D' E : w063846} {Γ : Subgroup (w473129 D.n)} {𝓕 : Set (w295602 D.n ℝ → ℂ)} (v : w579524) (zp : w789668)
include v

include zp in
theorem w227120 (h : v080436 D Γ 𝓕) : w716924 D.L D.y₀ Γ ∧ w515360 D.L D.y₀ Γ := by
  have k : ∀ V S, w810138.F.w989219 D.X 𝓕 V → IsLeast {S | w733592 D.L D.y₀ Γ S ∧ V ⊆ S} S → ∃ W, w810138.F.v556251 D.X 𝓕 W ∧
      ¬ V ⊆ W ∧ ∀ T, w733592 D.L D.y₀ Γ T → w810138.F.dim D.X 𝓕 V + w810138.F.dim D.X 𝓕 T < w810138.F.dim D.X 𝓕 S → V ∩ T ⊆ W :=
    fun V S w s => (h.v187697 v zp w).imp fun W a => ⟨a.1, a.2.1, fun T t d p u => by_contra fun z => by
      have b := a.2.2 p u.1 z
      have := h.w788870 v t u.2
      rw [w873941 v.n1 h.n s] at b
      omega⟩
  have c : ∀ V S, w810138.F.w989219 D.X 𝓕 V → w810138.F.dim D.X 𝓕 V = 1 → IsLeast {S | w733592 D.L D.y₀ Γ S ∧ V ⊆ S} S →
      ∃ F : Set (w295602 D.n ℝ), F.Finite ∧ ∀ T, w733592 D.L D.y₀ Γ T → T ⊆ S → w810138.F.dim D.X 𝓕 T + 2 ≤ w810138.F.dim D.X 𝓕 S →
        ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, v089970 γ J ∈ F := fun V S w d s => by
    obtain ⟨W, a, b, c⟩ := k V S w s
    obtain ⟨i, cp, -, -, st⟩ := v.n1 _ _ _ h.n
    obtain ⟨f, u⟩ := cp _ (i V W w.1 a)
    refine ⟨_, f.image fun Y => Classical.epsilon (· ∈ Y), fun T t _ l J j => ?_⟩
    obtain ⟨Y, y, m⟩ := u.le ⟨j.1, c T t (by omega) j⟩
    have := (st Y y.1.1).2 V w ⟨y.1.2.trans inter_subset_left, fun z => b (z.trans (y.1.2.trans inter_subset_right))⟩
    obtain ⟨γ, g, _, rfl, z⟩ := (w265577 v.n1 h.n (h.v749107 (w253824 w.1 j.1)).1 y.1.1
      (h.w604837 y.1.1.1 (singleton_subset_iff.2 m)) (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) y.1.1.2.1)
    exact ⟨γ, g, Y, y, z⟩
  unfold w716924 w515360 dim v043199 w989219
  rw [h.e]
  exact ⟨fun V S w s => (k V S w s).imp fun _ a => ⟨a.1, a.2.1, fun T t _ => a.2.2 T t⟩, c⟩

section
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : w295602 D.n ℝ} (h : w028215 e) {Γ' : Subgroup (w473129 D'.n)} {Δ : Subgroup (w473129 E.n)}
  {𝓕' : Set (w295602 D'.n ℝ → ℂ)} {𝓖 : Set (w295602 E.n ℝ → ℂ)} (g : w478217 e Γ Γ' Δ) (a : v080436 D Γ 𝓕) (a' : v080436 D' Γ' 𝓕') (b : v080436 E Δ 𝓖)
  {V : Set (w295602 D'.n ℝ)} (u : x ∈ D.X) (w : w810138.F.w989219 D'.X 𝓕' V)
include h g a a' b u w
theorem w404828 : w810138.F.w989219 E.X 𝓖 (w279451 e (w059429 Γ {x}) V) ∧ w810138.F.dim E.X 𝓖 (w279451 e (w059429 Γ {x}) V) ≤ w810138.F.dim D'.X 𝓕' V ∧
    ∀ W, w810138.F.v556251 E.X 𝓖 W → V ⊆ v276258 e x W → w279451 e (w059429 Γ {x}) V ⊆ W := by
  have mv : ∀ W, w810138.F.v556251 E.X 𝓖 W → ∀ γ ∈ Γ, ∀ s t, w426023 e s t ∈ W → w426023 e (v089970 γ s) t ∈ W := fun W c γ m s t k => by
    have := b.v308409 c ((g _).2 ⟨γ, m, 1, one_mem _, rfl⟩) k
    rwa [w055416, v834731] at this
  have le : ∀ Y W, w810138.F.v556251 E.X 𝓖 W → Y ⊆ v276258 e x W → w279451 e (w059429 Γ {x}) Y ⊆ W := by
    rintro Y W c l _ ⟨_, ⟨γ, m, _, rfl, rfl⟩, y, t, rfl⟩
    exact mv W c γ m _ y (l t)
  have ge : ∀ W, w810138.F.v556251 E.X 𝓖 W → W ⊆ w279451 e (w059429 Γ {x}) V → W ⊆ w279451 e (w059429 Γ {x}) (v276258 e x W) := fun W c l z t => by
    obtain ⟨_, ⟨γ, m, s, rfl, rfl⟩, y, -, rfl⟩ := l t
    have := mv W c _ (inv_mem m) _ y t
    rw [w303234] at this
    exact w299174.2 ⟨⟨γ, m, _, rfl, rfl⟩, this⟩
  have o : x ∈ w059429 Γ {x} := w828154 _ _ rfl
  have cl := fun Y => w508553 h v g a a' b (V := Y) (a.v749107 u).1.1
  have s : w810138.F.w989219 E.X 𝓖 (w279451 e (w059429 Γ {x}) V) := ⟨cl V w.1, w.2.1.elim fun y t => ⟨_, w299174.2 ⟨o, t⟩⟩,
    fun A B p q l => (w.2.2 _ _ (w741610 h v g a' b p u) (w741610 h v g a' b q u) fun y t => l (w299174.2 ⟨o, t⟩)).imp
      (le V A p) (le V B q)⟩
  obtain ⟨c, c1, c2⟩ := ((v.n1 _ _ _ b.n).2.2.2.2 _ s).1.1
  refine ⟨s, ((v.n1 _ _ _ a'.n).2.2.2.2 _ w).1.2 ⟨fun i => v276258 e x (c i), fun i j l => lt_of_le_not_ge (fun _ t => (c1 l).le t)
    fun t => (c1 l).not_ge ((ge _ (c2 j).1.1 (c2 j).2).trans (le _ _ (c2 i).1.1 t)), fun i => ⟨⟨w741610 h v g a' b (c2 i).1.1 u,
      (c2 i).1.2.1.elim fun _ t => let ⟨_, _, y, t, _⟩ := ge _ (c2 i).1.1 (c2 i).2 t; ⟨y, t⟩, fun A B p q l => ?_⟩,
      fun y t => (w299174.1 ((c2 i).2 t)).2⟩⟩, le V⟩
  exact ((c2 i).1.2.2 _ _ (cl A p) (cl B q) fun z t => let ⟨s, m, y, t, k⟩ := ge _ (c2 i).1.1 (c2 i).2 t
    (l t).imp (fun t => ⟨s, m, y, t, k⟩) fun t => ⟨s, m, y, t, k⟩).imp (fun l y t => (w299174.1 (l t)).2) fun l y t => (w299174.1 (l t)).2
include zp
theorem w962462 (d : ∀ W, w810138.F.v556251 D'.X 𝓕' W → {y | E.sd (w426023 e x y) ≤ D.sd x} ∩ V ⊆ W → V ⊆ W) :
    ∃ U y, D'.w496948 U y ∧ V = w059429 Γ' (D'.v460018 U y) := by
  obtain ⟨s, s1, s2⟩ := w404828 v h g a a' b u w
  obtain ⟨Z, w617143, w020316, w209388⟩ := b.v187697 v zp s
  obtain ⟨y, ⟨w223984, y2⟩, w501625⟩ := not_subset.1 fun l => w020316 (s2 Z w617143 (d _ (w741610 h v g a' b w617143 u) l))
  obtain ⟨T, t⟩ := (b.snd v).2 _ s
  have o : ∀ y ∈ V, w426023 e x y ∈ w279451 e (w059429 Γ {x}) V := fun y m => w299174.2 ⟨w828154 _ _ rfl, m⟩
  have k := w209388 _ (o y y2) w501625
  rw [w873941 v.n1 b.n t] at k
  obtain ⟨G, m, rfl, l⟩ := v233583 h v g a' b t.1.1 w (fun y m => t.1.2 (o y m)) y2
  rw [(b.w384715 _ _ (L.w115923 m)).2, w900787 h m] at k
  have : D.sd x ≤ _ := w914503 (w731507 (w546915 h m))
  have w223984 : E.sd (w426023 e x y) ≤ D.sd x := w223984
  obtain ⟨f1, f2⟩ := a'.w384715 _ _ (w697107 h m).1
  exact ⟨_, y, (w697107 h m).1, w265577 v.n1 a'.n w f1 l (by omega)⟩
end

omit v in
theorem w491068 {n m : ℕ} (L : w148367 n) (L' : w148367 m) (P) : w548916 L L' P ⊆ w832418 L L' P := by
  rintro _ ⟨U, φ, ⟨a, b⟩, c, rfl⟩
  refine ⟨U.map (LinearMap.id.prod φ.mulVecLin), ?_, ?_, fun t ⟨s, _, k⟩ => ?_⟩
  · rintro _ ⟨s, u, rfl⟩ _ ⟨t, w, rfl⟩
    exact ⟨_, a s u t w, Prod.ext rfl (c s u t w)⟩
  · refine (w581521.L.w934931 (W := (Submodule.span ℝ _).comap (LinearMap.id.prod (w343542 φ).mulVecLin))).2
      (fun s u => Submodule.subset_span ?_) b
    exact ⟨_, ⟨s, u, rfl⟩, Prod.ext rfl (w581521.L.w506176 φ s)⟩
  · obtain rfl : s = 0 := congrArg Prod.fst k
    obtain rfl : t = 0 := (congrArg Prod.snd k).symm.trans (mulVec_zero φ)
    exact (congrArg _ (funext fun _ => Rat.cast_zero)).trans (mulVec_zero _)
omit v in
theorem w140303 {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : w028215 e) {x y} (u : x ∈ D.X) (w : y ∈ D'.X) (a : y ∈ w832418 D'.L D.L x) :
    E.sd (w426023 e x y) ≤ D.sd x := by
  obtain ⟨G, a, b, c⟩ := a
  refine (w556610 h (G := G.map (w900012 ℚ e)) ⟨(w719340 h x y).2 ⟨u, w⟩, ?_, (Submodule.span_le (p := (w398963 _).comap (w900012 ℝ e))).2 ?_ b⟩).trans
    (add_le_of_nonpos_right ((w914503 inf_le_left).trans ?_))
  · rintro _ ⟨p, s, rfl⟩ _ ⟨q, t, rfl⟩
    exact ⟨_, a p s q t, (w936440 h _ _ _ _).symm⟩
  · rintro _ ⟨p, s, rfl⟩
    exact (congrArg (· ∈ w398963 _) (w829578 p.1 p.2)).mp (L.w663332 ⟨p, s, rfl⟩)
  · suffices k : w398963 (w595371 e (G.map (w900012 ℚ e))) ⊓ D'.pp y = ⊥ from le_of_eq (by rw [w063846.w457948, k, finrank_bot]; rfl)
    refine eq_bot_iff.2 fun t s => ?_
    have : ad D'.L ℝ y *ᵥ t = 0 := L.w922871 (W := ⊥) (U := w595371 e (G.map (w900012 ℚ e))) (fun r ⟨p, i, j⟩ => c r (by
      obtain ⟨w630743, w367541⟩ : p.1 = 0 ∧ p.2 = r := (w584070 _ _ _ _).1 j
      rw [← w630743, ← w367541]
      exact i)) t s.1
    exact neg_eq_zero.1 ((L.w769347 w s.2).symm.trans (by rw [this, mulVec_zero]))
include zp in
theorem w751607 (h : v080436 D Γ 𝓕) : w572025 D.L D.y₀ Γ := fun m L' P p V w => by
  suffices k : w486858 D.L D.y₀ Γ (w832418 D.L L' P) V → w634093 D.L D.y₀ Γ V from
    ⟨fun d => k fun W c l => d W c ((inter_subset_inter_left _ (w491068 _ _ P)).trans l), k⟩
  obtain ⟨E, e, w855738⟩ := v592540 ⟨m, L', P, p⟩ D
  have a := w365333 v.lv ((v.w899098 ⟨m, L', P, p⟩).1 3 three_pos)
  obtain ⟨Δ, g, b⟩ := w255969 w855738 v a h.ar
  unfold w989219 at w
  unfold w486858 w634093
  rw [h.e] at w ⊢
  rw [w057777]
  exact fun d => w962462 v zp w855738 g (w441847 v a) h (w441847 v b) (v929462 _) w fun W c l => d W c fun y t =>
    l ⟨w140303 w855738 (v929462 _) (w253824 w.1 t.2) t.1, t.2⟩

end w581521.v405338

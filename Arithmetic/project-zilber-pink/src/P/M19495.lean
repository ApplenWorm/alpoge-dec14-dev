import P.M58628

set_option autoImplicit false
noncomputable section
namespace w175273.J
open w581521 w175273.L w892357 w810138.F Matrix Metric MvPolynomial
open w581521.w234091.w544874 (w243096 w878830 w719340 w378067 w932835)
open w810138 (w478944 w750543 w890648)
open w228282 (w228578 v482476 w419489 w573246 w143928.mono w143928.v873474 w145791)
open w228282.N (w368519 w418514 w203803)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r} {κ S : Type}

theorem w599192 {f : ℂ → κ → ℂ} {m n : ℕ} (h : w890648 m f) (u : m ≤ n) : w890648 n f := fun j =>
  let ⟨P, a, b⟩ := h (j ∘ Fin.castLE (Nat.succ_le_succ u))
  ⟨rename (Fin.castLE (Nat.succ_le_succ u)) P, fun e => a (rename_injective _ (Fin.castLE_injective _) (e.trans (map_zero _).symm)),
    fun t m => (eval_rename _ _ _).trans (b t m)⟩
theorem w038129 : Countable (w810138.w467740 (g + r) × w473129 B.D.n) :=
  have : Countable (w810138.v460876 (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have : Countable (w427199 B.D.n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have : Countable (w473129 B.D.n) := Units.val_injective.countable
  inferInstance
def w153377 (Θ : B.P r → κ → ℂ) (𝔲 : w228282.Sub r) (PP : Finset (w473129 B.D.n)) (c : ℝ) (Q : S → ℕ → B.P r → Prop) : Prop :=
  ∀ (f : Finset (MvPolynomial κ ℂ)) (ε : ℝ), (∀ P ∈ f, ∃ e, P.IsHomogeneous e) → 0 < ε → ∃ C : ℝ, ∀ s (k N : ℕ) (F : Finset (B.P r)),
    1 ≤ N → (∀ p ∈ F, w583508 PP c p ∧ (∀ P ∈ f, eval (Θ p) P = 0) ∧ w457948 (w240665 𝔲 p) p = k ∧ Q s N p) → C * (N : ℝ) ^ ε < F.card →
    ∃ x : ℂ → B.P r, w676963 x ∧ x 0 ∈ F ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ P ∈ f, eval (Θ (x t)) P = 0) ∧
      ∀ l, w496948 l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ v460018 l (x 0)) → w890648 (1 + w457948 (l ⊓ w240665 𝔲 (x 0)) (x 0)) fun t => v811181 (x t)
theorem w583508.v509008 {PP c} {p : B.P r} (h : w583508 PP c p) : p ∈ B.X r := ⟨h.1.1, h.2.elim fun _ u => u.2.1⟩
variable (a : w481439) (x₀ : w037870) (w749342 : w432984) (l1 : w436873) (w419095 : w228282.w642562.w886607 𝔲) {PP : Finset (w473129 B.D.n)} {c : ℝ}
include a l1 w419095
theorem w850652 {Θ : B.P r → κ → ℂ} (h : ∀ (β : Type) [Fintype β] δ ε, 0 < ε → w873598 Θ β δ ε {p | w583508 PP c p}) :
    w153377 Θ 𝔲 PP c fun (_ : Unit) N p => ∃ l, w668408 l p ∧ w117227 l N ∧ v460018 l p ⊆ v460018 (w240665 𝔲 p) p := fun f ε hf hε => by
  choose e he using fun P : f => hf P P.2
  obtain ⟨δ, hδ⟩ := Finite.exists_le e
  refine (h f δ ε hε).imp fun C h _ k N F n1 hF hc => ?_
  choose! l w747348 w583709 w462446 using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', u, x, u1, rfl, w780697, w991243⟩ := h N F l (↑) n1 (fun P => ⟨_, hδ P, he P⟩)
    (fun p m => ⟨(hF p m).1, w747348 p m, w583709 p m, fun P => (hF p m).2.1 P P.2⟩) hc
  have L := (l1 g r B).2
  obtain ⟨w570428, w074350, -⟩ := ((L _ _).2 ((L _ _).1 (w747348 p' m')).1).2.2.1 _ u
  refine ⟨x, u1, m, fun t w P v => w780697 t w ⟨P, v⟩, fun k v w => w599192 (w991243 k v w) (Nat.add_le_add_left ?_ 1)⟩
  obtain ⟨⟨v1, v2⟩, v3, w490815⟩ := And.intro (w718281 a v w570428) (w718281 a v ((L _ _).1 ((l1 g r B).1 𝔲 w419095 _ (hF _ m).1.v509008).1).1)
  refine w505933 l1 v1 v3 ?_
  rw [v2, w490815, w074350, ← w118672 a l1 w419095 (hF _ m').1.v509008 (w462446 p' m' u) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  exact Set.inter_subset_inter_right _ (w462446 p' m')
omit l1 w419095
variable {B₂ : w892357 (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : w234091.w028215 e) [Fintype κ] {θ : w295602 B.D.n ℝ → κ → ℂ} {𝒯 w942810}
omit a in
theorem w693588 {s p s' p' : B.P r} (h : w403562 e s p = w403562 e s' p') : s = s' ∧ p = p' :=
  let ⟨u, v⟩ := w857999 (congrArg Prod.fst h)
  let ⟨u', v'⟩ := (w234091.w544874.w584070 _ _ _ _).1 (congrArg Prod.snd h)
  ⟨Prod.ext u u', Prod.ext v v'⟩
include q
theorem w228561 {α : Type} [Fintype α] {η : w810138.w300491 (g + r) → α → ℂ} (n1 : ∀ T ∈ w228282.w982834 g r, η T ≠ 0) (s1 : ∀ T ∈ w228282.w982834 g r,
    ∀ T' ∈ w228282.w982834 g r, w478944 (η T) (η T') → ∃ γ ∈ w228282.w457624 g r M, T' = w810138.v089970 γ.1 T) (hb : B.D.Base M θ w942810) {f : Finset (MvPolynomial (α × κ) ℂ)} (hf : ∀ P ∈ f, ∃ e, P.IsHomogeneous e) :
    ∃ (β : Type) (_ : Fintype β) (δ : ℕ), ∀ s ∈ B.X r, ∃ f₂ : β → MvPolynomial _ ℂ, (∀ k, ∃ e ≤ δ, (f₂ k).IsHomogeneous e) ∧
      (∀ p, (∀ P ∈ f, eval (w228768 η θ p) P = 0) → ∀ k, eval (w228768 (w897044 η) (w234091.w228768 e θ θ) (w403562 e s p)) (f₂ k) = 0) ∧
      ∀ z ∈ B₂.X (r + r), (∀ k, eval (w228768 (w897044 η) (w234091.w228768 e θ θ) z) (f₂ k) = 0) → ∃ s' ∈ B.X r, ∃ p ∈ B.X r, z = w403562 e s' p ∧
        (∃ γ : w810138.w467740 (g + r) × w473129 B.D.n, v481252 γ.1 γ.2 s = s') ∧ ∀ P ∈ f, eval (w228768 η θ p) P = 0 := by
  choose d hd using fun P : f => hf P P.2
  obtain ⟨δ, hδ⟩ := Finite.exists_le d
  obtain ⟨ι, e1⟩ : ∃ ι : α × κ → α × κ → _, ∀ (s p : B.P r) i j, w228768 (w897044 η) (w234091.w228768 e θ θ) (w403562 e s p) (ι i j) =
      w228768 η θ s i * w228768 η θ p j := ⟨fun i j => (some (i.1, j.1), i.2, j.2), fun s p i j => by
    simp only [w228768, w403562, w897044, w370317, w902355, w234091.w228768, w556606, w682564, Option.elim]
    ring⟩
  have e2 : ∀ (s p : B.P r) i (P : f), eval (w228768 (w897044 η) (w234091.w228768 e θ θ) (w403562 e s p)) (rename (ι i) P.1) =
      w228768 η θ s i ^ d P * eval (w228768 η θ p) P.1 := fun s p i P => by
    rw [eval_rename, show w228768 (w897044 η) (w234091.w228768 e θ θ) (w403562 e s p) ∘ ι i = w228768 η θ s i • w228768 η θ p from funext (e1 s p i), w145791 (hd P)]
  have n0 : ∀ p ∈ B.X r, ∃ i, w228768 η θ p i ≠ 0 := fun p h =>
    let ⟨i, u⟩ := Function.ne_iff.1 (n1 _ h.1); let ⟨j, v⟩ := Function.ne_iff.1 (hb.model.ne _ h.2); ⟨(i, j), mul_ne_zero u v⟩
  refine ⟨(κ × κ) ⊕ ((α × κ) × f) ⊕ (α × κ) × (α × κ) × α × κ, inferInstance, δ + 1, fun s hs => ⟨Sum.elim (fun j => X (none, j)) (Sum.elim
      (fun i => rename (ι i.1) i.2.1) fun i => C (w228768 η θ s i.1) * X (ι i.2.1 i.2.2) - C (w228768 η θ s i.2.1) * X (ι i.1 i.2.2)),
    ?_, fun p m => ?_, ?_⟩⟩
  · rintro (j | i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [⟨1, le_add_self, isHomogeneous_X _ _⟩, ⟨_, (hδ i.2).trans le_self_add, (hd i.2).rename_isHomogeneous⟩,
      ⟨1, le_add_self, (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)⟩]
  · rintro (j | i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, eval_C, eval_X, e1]
    · simp only [w228768, w897044, w403562, w370317, w902355, Option.elim, if_true, zero_mul]
    · rw [e2, m _ i.2.2, mul_zero]
    · ring
  rintro ⟨T, y⟩ w u
  obtain ⟨y, y', rfl⟩ := w738141 e y
  obtain ⟨v2, v3⟩ := (q.2.1 _ _).1 w.2
  obtain ⟨T, T', rfl⟩ : ∃ s p, T = w228578 s p := ⟨_, _, by_contra fun v => by
    obtain ⟨⟨i, w490815⟩, j, w269817⟩ := And.intro (Function.ne_iff.1 (hb.model.ne _ v2)) (Function.ne_iff.1 (hb.model.ne _ v3))
    have := u (.inl (i, j))
    rw [Sum.elim_inl, eval_X, w228768, w897044, Option.elim, if_neg v, one_mul] at this
    simp only [w234091.w228768, w556606, w682564] at this
    exact mul_ne_zero w490815 w269817 this⟩
  obtain ⟨w623771, w094963⟩ := ((a.l.w055765 g r g r).1 _ _).1.1 w.1
  change ∀ k, eval (w228768 _ _ (w403562 e (T, y) (T', y'))) _ = 0 at u
  obtain ⟨⟨i, v1⟩, ⟨i', v6⟩, j, w224244⟩ := And.intro (n0 s hs) (And.intro (n0 (T, y) ⟨w623771, v2⟩) (n0 (T', y') ⟨w094963, v3⟩))
  refine ⟨(T, y), ⟨w623771, v2⟩, (T', y'), ⟨w094963, v3⟩, rfl, ?_, fun P m => ?_⟩
  · have w490815 : w228768 η θ (T, y) = (w228768 η θ (T, y) i / w228768 η θ s i) • w228768 η θ s := funext fun k => by
      have := u (.inr (.inr (i, k, j)))
      simp only [Sum.elim_inr, map_sub, map_mul, eval_C, eval_X, e1] at this
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v1]
      exact mul_right_cancel₀ w224244 (by linear_combination this)
    obtain ⟨v6, w269817⟩ := w357994 (u := η s.1) (v := θ s.2) ⟨_, fun v => v6 (by rw [w490815, v, zero_smul]; rfl), w490815⟩ (n1 _ w623771)
      (hb.model.ne _ v2)
    obtain ⟨⟨γ, -, w094963⟩, γ', -, w224244⟩ := And.intro (s1 _ hs.1 _ w623771 v6) ((hb.sep _ hs.2 _ v2).1 w269817)
    exact ⟨(γ, γ'), Prod.ext w094963.symm w224244.symm⟩
  · have := u (.inr (.inl (i', ⟨P, m⟩)))
    rw [Sum.elim_inr, Sum.elim_inl, e2] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ v6)
include x₀
omit a in
theorem w673986 {z : ℂ → B₂.P (r + r)} (u : w676963 z) {s p : B.P r} (u0 : z 0 = w403562 e s p) {Q : B.P r → Prop} (h : ∀ t ∈ ball (0 : ℂ) 1,
    ∃ s' ∈ B.X r, ∃ p ∈ B.X r, z t = w403562 e s' p ∧ (∃ γ : w810138.w467740 (g + r) × w473129 B.D.n, v481252 γ.1 γ.2 s = s') ∧ Q p) : ∃ x : ℂ → B.P r, w676963 x ∧
      p = x 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, z t = w403562 e s (x t) ∧ Q (x t)) ∧ ∀ n, w890648 n (fun t => v811181 (z t)) → w890648 n fun t => v811181 (x t) := by
  obtain ⟨φ, φ', k⟩ : ∃ φ φ' : _ → _, ∀ s ∈ B.X r, ∀ p ∈ B.X r, ∀ i, v811181 s i = v811181 (w403562 e s p) (φ i) ∧ v811181 p i = v811181 (w403562 e s p) (φ' i) :=
    ⟨Sum.map (Prod.map (w573246 g r g r ∘ .inl) (w573246 g r g r ∘ .inl)) (e ∘ .inl),
      Sum.map (Prod.map (w573246 g r g r ∘ .inr) (w573246 g r g r ∘ .inr)) (e ∘ .inr), fun s u p v => Sum.rec
        (fun i => ⟨congrFun₂ (w370317 s.1 p.1).symm i.1 i.2, congrFun₂ (w902355 s.1 p.1).symm i.1 i.2⟩) fun i =>
          ⟨((congrFun (w378067 q x₀.ch u.2 v.2) _).trans (w932835 _ _ (.inl i))).symm,
            ((congrFun (w378067 q x₀.ch u.2 v.2) _).trans (w932835 _ _ (.inr i))).symm⟩⟩
  choose! w w247127 x x1 d1 d2 d3 using h
  replace k : ∀ t ∈ ball (0 : ℂ) 1, ∀ i, v811181 (w t) i = v811181 (z t) (φ i) ∧ v811181 (x t) i = v811181 (z t) (φ' i) := fun t m => by
    rw [d1 t m]; exact k _ (w247127 t m) _ (x1 t m)
  have w485701 : w750543 fun t => v811181 (w t) := fun i => (w631636 u _).congr fun t m => (k t m i).1
  have w531433 : w750543 fun t => v811181 (x t) := fun i => (w631636 u _).congr fun t m => (k t m i).2
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  obtain ⟨w644158, w624631⟩ := w693588 (u0.symm.trans (d1 0 z0))
  have := w038129 (B := B) (r := r)
  have w933416 : ∀ t ∈ ball (0 : ℂ) 1, z t = w403562 e s (x t) := fun t m => by
    rw [d1 t m, w133661 x₀ (w247127 t m) (w247127 0 z0) (funext fun i =>
      (Set.countable_range fun γ : w810138.w467740 (g + r) × w473129 B.D.n => v811181 (v481252 γ.1 γ.2 s) i).isTotallyDisconnected _
        (Set.image_subset_iff.2 fun t w => (d2 t w).imp fun _ e => congrArg (v811181 · i) e)
        ((convex_ball _ _).isPreconnected.image _ (w485701 i).continuousOn) ⟨t, m, rfl⟩ ⟨0, z0, rfl⟩), ← w644158]
  exact ⟨x, ⟨⟨fun i => w531433 (.inl i), fun t m => (x1 t m).1⟩, fun i => w531433 (.inr i), fun t m => (x1 t m).2,
    u.2.2.2.imp fun t m => ⟨m.1, fun v => m.2 (by rw [w933416 t m.1, v, w933416 0 z0])⟩⟩, w624631, fun t m => ⟨w933416 t m, d3 t m⟩,
    fun n v j => (v (φ' ∘ j)).imp fun P o => ⟨o.1, fun t m => (congrArg (eval · P) (funext fun i => (k t m (j i)).2)).trans (o.2 t m)⟩⟩
include l1 w419095
theorem w829085 (y₀ : w281848) (two : w616915) (w841755 : w228282.w521616 g r M 𝒯) (hb : B.D.Base M θ w942810) (h : ∀ (β : Type) [Fintype β] δ ε, 0 < ε →
      w873598 (w228768 (w897044 (w228282.co M)) (w234091.w228768 e θ θ)) β δ ε {z | ∃ s p : B.P r, w583508 PP c s ∧ w583508 PP c p ∧ z = w403562 e s p}) :
    w153377 (w228768 (w228282.co M) θ) 𝔲 PP c fun (s : {s : B.P r // w583508 PP c s}) => w096865 e 𝔲 s.1 := fun f ε hf hε => by
  classical
  obtain ⟨E₂, e₂, q₂⟩ := y₀.pd B.E B.E
  obtain ⟨w731930, -⟩ := two g r B B B₂ e E₂ e₂ q q₂
  obtain ⟨β, _, δ, k⟩ := w228561 a q (fun T h => let ⟨i, u⟩ := (w841755.off T h).2 none; Function.ne_iff.2 ⟨_, u⟩) w841755.sep hb hf
  refine (h β δ ε hε).imp fun C h ⟨s, hs⟩ _ N F w966260 hF hc => ?_
  obtain ⟨f₂, f1, f2, w207706⟩ := k s hs.v509008
  choose! l w747348 w583709 w462446 using fun p m => (hF p m).2.2.2
  have w842588 : Function.Injective (w403562 e s) := fun _ _ v => (w693588 v).2
  obtain ⟨π, e2⟩ := w842588.hasLeftInverse
  obtain ⟨_, m₁, _, m₂, u, z, u1, u0, w780697, w991243⟩ := h N (F.image (w403562 e s)) (l ∘ π) f₂ w966260 f1 (Finset.forall_mem_image.2 fun p m => by
      rw [Function.comp_apply, e2]
      exact ⟨⟨s, p, hs, (hF p m).1, rfl⟩, w747348 p m, w583709 p m, f2 p (hF p m).2.1⟩) (by rwa [Finset.card_image_of_injective _ w842588])
  obtain ⟨⟨p, m, rfl⟩, p', m', rfl⟩ := And.intro (Finset.mem_image.1 m₁) (Finset.mem_image.1 m₂)
  rw [Function.comp_apply, e2] at u w991243
  obtain ⟨x, x1, rfl, w838305, w862646⟩ := w673986 x₀ q u1 u0 fun t w => w207706 _ (w231901 u1 t w) (w780697 t w)
  refine ⟨x, x1, m, fun t w => (w838305 t w).2, fun k v w => ?_⟩
  have L := (l1 _ (r + r) B₂).2
  have ad := (((L _ _).1 (w747348 p' m')).2 _).1 u
  obtain ⟨w570428, w074350⟩ := (L _ _).1 ad
  obtain ⟨v3, w490815⟩ := w718281 a v (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 w419095 _ (hF _ m).1.v509008).1).1
  obtain ⟨⟨k₂, w456038, w475049, -⟩, k₃, w303567, w824431, w353047⟩ := And.intro (w731930 s hs.v509008 k _ v) (w731930 s hs.v509008 _ _ v3)
  obtain ⟨v1, v2⟩ := w718281 a w456038 w570428
  refine w599192 (w862646 _ (w991243 k₂ w456038 fun t o => w475049.ge ⟨_, w t o, (w838305 t o).1.symm⟩)) (Nat.add_le_add_left ((w505933 l1 v1 w303567 ?_).trans w353047.le) 1)
  rw [v2, w475049, w824431, w490815, ← w118672 a l1 w419095 (hF _ m').1.v509008 (w462446 p' m' _ (hF _ m).1.v509008 ad) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  rintro _ ⟨⟨o, w802905, rfl⟩, w538570⟩
  exact ⟨o, ⟨w802905, w462446 p' m' o ((((l1 g r B).2 _ _).2 v).2.1 w802905) ((w074350 _).1 w538570)⟩, rfl⟩
end w175273.J

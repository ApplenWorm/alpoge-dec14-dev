import P.M06243
import P.M85523

set_option autoImplicit false
noncomputable section
namespace w581521.v405338
open Matrix Set w581521.v568754 w581521.w234091 w581521.w234091.w544874 Module
open v805736.w446365 (w844588 w253824)
variable {D D' E : w063846} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : w295602 D.n ℝ} {y : w295602 D'.n ℝ} {G : w508236 E.n}

variable (e) in
def v825352 (G : w508236 E.n) : w508236 D.n := (G.comap (w900012 ℚ e)).map (LinearMap.fst ℚ _ _)
variable (e) in
def w595371 (G : w508236 E.n) : w508236 D'.n := (G.comap (w900012 ℚ e)).comap (LinearMap.inr ℚ _ _)
theorem w079738 {a} : a ∈ v825352 e G ↔ ∃ b, w426023 e a b ∈ G := ⟨fun ⟨p, u, k⟩ => ⟨p.2, k ▸ u⟩, fun ⟨b, u⟩ => ⟨(a, b), u, rfl⟩⟩
theorem w458773 {b} : b ∈ w595371 e G ↔ w426023 e 0 b ∈ G := Iff.rfl
theorem w308360 (φ : ℝ →ₗ[ℚ] ℚ) : φ ∘ w426023 e x y = w426023 e (φ ∘ x) (φ ∘ y) := w626122 x y φ
theorem w174125 : y ∈ w398963 (w595371 e G) ↔ w426023 e 0 y ∈ w398963 G := by
  simp only [L.w990276, w308360, w458773]
  exact forall_congr' fun φ => by rw [show φ ∘ (0 : w295602 D.n ℝ) = 0 from funext fun _ => φ.map_zero]
theorem w170043 : x ∈ w398963 (v825352 e G) ↔ ∃ y, w426023 e x y ∈ w398963 G := by
  refine ⟨fun u => ?_, fun ⟨y, u⟩ => L.w990276.2 fun φ => w079738.2 ⟨_, w308360 φ ▸ L.w990276.1 u φ⟩⟩
  obtain ⟨p, a, b⟩ := (L.w934931 (W := ((w398963 G).comap (w900012 ℝ e)).map (LinearMap.fst ℝ _ _))).2 (fun a u =>
    let ⟨b, u⟩ := w079738.1 u; ⟨(w729349 a, w729349 b), (congrArg (· ∈ w398963 G) (w829578 a b)).mp (L.w663332 u), rfl⟩) u
  exact ⟨p.2, b ▸ a⟩
variable (e) in
def v276258 (x : w295602 D.n ℝ) (W : Set (w295602 E.n ℝ)) : Set (w295602 D'.n ℝ) := {y | w426023 e x y ∈ W}
variable (e) in
def w279451 (Z : Set (w295602 D.n ℝ)) (V : Set (w295602 D'.n ℝ)) : Set (w295602 E.n ℝ) := {z | ∃ x ∈ Z, ∃ y ∈ V, z = w426023 e x y}
theorem w299174 {Z V} : w426023 e x y ∈ w279451 e Z V ↔ x ∈ Z ∧ y ∈ V :=
  ⟨fun ⟨_, a, _, b, k⟩ => let ⟨c, d⟩ := (w584070 _ _ _ _).1 k; ⟨c ▸ a, d ▸ b⟩, fun u => ⟨_, u.1, _, u.2, rfl⟩⟩
variable (e) in
def w070579 : w473129 D.n × w473129 D'.n →* w473129 E.n :=
  MonoidHom.mk' (fun p => v908891 e p.1 p.2) fun p q => Units.ext (map_mul (w601501 ℤ e) (p.1.1, p.2.1) (q.1.1, q.2.1))
variable (e) in
def w478217 (Γ : Subgroup (w473129 D.n)) (Γ' : Subgroup (w473129 D'.n)) (Δ : Subgroup (w473129 E.n)) : Prop :=
  ∀ γ, γ ∈ Δ ↔ ∃ α ∈ Γ, ∃ β ∈ Γ', γ = v908891 e α β

variable (h : w028215 e)
include h
theorem w546915 (a : E.w668408 G (w426023 e x y)) : D.w668408 (v825352 e G) x :=
  ⟨((w719340 h x y).1 a.1).1, fun _ u _ v => let ⟨_, u⟩ := w079738.1 u; let ⟨_, v⟩ := w079738.1 v
    w079738.2 ⟨_, (congrArg (· ∈ G) (w936440 h _ _ _ _)).mp (a.2.1 _ u _ v)⟩, w170043.2 ⟨y, a.2.2⟩⟩
theorem w697107 (a : E.w668408 G (w426023 e x y)) : D'.w496948 (w595371 e G) y ∧ v276258 e x (E.v460018 G (w426023 e x y)) = D'.v460018 (w595371 e G) y := by
  obtain ⟨b, c⟩ := (w719340 h x y).1 a.1
  refine ⟨⟨c, fun s u t v => ?_, fun s u => w174125.2 ?_⟩, Set.ext fun t => and_congr ((w719340 h x t).trans (and_iff_right b)) ?_⟩
  · have := a.2.1 _ (w458773.1 u) _ (w458773.1 v)
    rwa [w936440 h, mulVec_zero] at this
  · have : ad E.L ℝ _ *ᵥ _ ∈ _ := L.w383338 a.2.1 _ a.2.2 _ (w174125.1 (L.w663332 u))
    rwa [w936440 h, mulVec_zero] at this
  · rw [w155990, sub_self, w174125]
theorem w252908 {a b} : w426023 e a b ∈ E.pp (w426023 e x y) ↔ a ∈ D.pp x ∧ b ∈ D'.pp y := by
  refine ⟨fun ⟨z, k⟩ => ?_, fun ⟨⟨s, u⟩, t, v⟩ => ⟨w426023 e s t, u ▸ v ▸ w936440 h _ _ _ _⟩⟩
  obtain ⟨s, t, rfl⟩ := w133794 e z
  obtain ⟨u, v⟩ := (w584070 _ _ _ _).1 ((w936440 h _ _ _ _).symm.trans k)
  exact ⟨⟨s, u⟩, t, v⟩
theorem w900787 (a : E.w668408 G (w426023 e x y)) : E.w457948 G (w426023 e x y) = D.w457948 (v825352 e G) x + D'.w457948 (w595371 e G) y := by
  let Q := (w398963 G ⊓ E.pp (w426023 e x y)).comap (w900012 ℝ e)
  have q : finrank ℝ ↥(w398963 G ⊓ E.pp (w426023 e x y)) = finrank ℝ Q := by
    rw [← Submodule.map_comap_eq_of_surjective (f := w900012 ℝ e) (fun z => let ⟨s, t, k⟩ := w133794 e z; ⟨(s, t), k.symm⟩)
      (w398963 G ⊓ E.pp (w426023 e x y))]
    exact (Submodule.equivMapOfInjective _ (fun p q k => Prod.ext ((w584070 _ _ _ _).1 k).1 ((w584070 _ _ _ _).1 k).2) Q).finrank_eq.symm
  have r := ((LinearMap.fst ℝ _ _).domRestrict Q).finrank_range_add_finrank_ker
  have r1 : Q.map (LinearMap.fst ℝ _ _) = w398963 (v825352 e G) ⊓ D.pp x := by
    refine le_antisymm (fun _ ⟨p, u, k⟩ => k ▸ ⟨w170043.2 ⟨_, u.1⟩, ((w252908 h).1 u.2).1⟩) fun s u => ?_
    obtain ⟨t, v⟩ := w170043.1 u.1
    have w : ad E.L ℝ _ *ᵥ ad E.L ℝ _ *ᵥ _ ∈ _ := L.w383338 a.2.1 _ a.2.2 _ (L.w383338 a.2.1 _ a.2.2 _ v)
    rw [w936440 h, w936440 h, L.w769347 (w546915 h a).1 u.2] at w
    exact neg_mem_iff.1 ⟨(_, _), ⟨w, (w252908 h).2 ⟨neg_mem u.2, _, rfl⟩⟩, rfl⟩
  have r2 : Q ⊓ LinearMap.ker (LinearMap.fst ℝ _ _) = (w398963 (w595371 e G) ⊓ D'.pp y).map (LinearMap.inr ℝ _ _) := by
    refine le_antisymm (fun ⟨s, t⟩ u => ?_) fun _ ⟨t, u, k⟩ => k ▸ ⟨⟨w174125.1 u.1, (w252908 h).2 ⟨zero_mem _, u.2⟩⟩, rfl⟩
    obtain rfl : s = 0 := u.2
    exact ⟨t, ⟨w174125.2 u.1.1, ((w252908 h).1 u.1.2).2⟩, rfl⟩
  rw [LinearMap.range_domRestrict, r1, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq Q,
    Submodule.map_comap_subtype, r2, ← (Submodule.equivMapOfInjective _ LinearMap.inr_injective _).finrank_eq, ← q,
    L.w396689 (L.w115923 a), L.w396689 (L.w115923 (w546915 h a)), L.w396689 (w697107 h a).1] at r
  omega
theorem w556610 (a : E.w668408 G (w426023 e x y)) : E.sd (w426023 e x y) ≤ D.sd x + D'.w457948 (w595371 e G ⊓ D'.v804134 y) y := by
  obtain ⟨b, c⟩ := (w719340 h x y).1 a.1
  have k : E.v804134 (w426023 e x y) ≤ ((D.v804134 x).prod (D'.v804134 y)).map (w900012 ℚ e) := w731507 ⟨a.1, by
    rintro _ ⟨p, u, rfl⟩ _ ⟨q, v, rfl⟩
    exact ⟨(_, _), ⟨(L.w958473 b).2.1 _ u.1 _ v.1, (L.w958473 c).2.1 _ u.2 _ v.2⟩, (w936440 h _ _ _ _).symm⟩,
    L.w990276.2 fun φ => ⟨(_, _), ⟨L.w990276.1 (L.w958473 b).2.2 φ, L.w990276.1 (L.w958473 c).2.2 φ⟩, (w308360 φ).symm⟩⟩
  have k' : ∀ s t, w426023 e s t ∈ E.v804134 (w426023 e x y) → s ∈ D.v804134 x ∧ t ∈ D'.v804134 y := fun s t u =>
    let ⟨_, v, w⟩ := k u; let ⟨w247127, w187560⟩ := (w584070 _ _ _ _).1 w; ⟨w247127 ▸ v.1, w187560 ▸ v.2⟩
  exact (w900787 h (L.w958473 a.1)).le.trans (add_le_add (w914503 fun s u => (w079738.1 u).elim fun t w => (k' s t w).1)
    (w914503 fun t u => ⟨w731507 a u, (k' 0 t u).2⟩))

variable {Γ : Subgroup (w473129 D.n)} {Γ' : Subgroup (w473129 D'.n)} {Δ : Subgroup (w473129 E.n)} (v : w579524)
include v
theorem w533209 : w478217 e (D.w499190 3) (D'.w499190 3) (E.w499190 3) := w005403 h v.lv dvd_rfl
theorem w255969 (a : v724242 D.L D.y₀ Γ) (a' : v724242 D'.L D'.y₀ Γ') : ∃ Δ, w478217 e Γ Γ' Δ ∧ v724242 E.L E.y₀ Δ := by
  obtain ⟨a, T, t, b⟩ := a
  obtain ⟨a', T', t', b'⟩ := a'
  obtain ⟨-, R, r, c⟩ := w365333 v.lv ((v.w899098 E).1 3 three_pos)
  refine ⟨(Γ.prod Γ').map (w070579 e), fun γ => ⟨fun ⟨p, u, k⟩ => ⟨_, u.1, _, u.2, k.symm⟩, fun ⟨α, u, β, w, k⟩ =>
    ⟨(α, β), ⟨u, w⟩, k.symm⟩⟩, fun _ ⟨p, u, k⟩ => k ▸ (w825361 h _ _).2 ⟨a _ u.1, a' _ u.2⟩, _,
    r.image2 (fun s p => s * w070579 e p) (t.prod t'), fun γ g => ?_⟩
  obtain ⟨s, u, k⟩ := c γ g
  obtain ⟨α, m, β, m', k⟩ := (w533209 h v _).1 k
  obtain ⟨i, w, l⟩ := b α (v905798 v.lv m)
  obtain ⟨i', w', l'⟩ := b' β (v905798 v.lv m')
  refine ⟨_, ⟨s, u, (i, i'), ⟨w, w'⟩, rfl⟩, (i, i')⁻¹ * (α, β), ⟨l, l'⟩, ?_⟩
  rw [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc, k]
  rfl

variable {𝓕 : Set (w295602 D.n ℝ → ℂ)} {𝓕' : Set (w295602 D'.n ℝ → ℂ)} {𝓖 : Set (w295602 E.n ℝ → ℂ)} (g : w478217 e Γ Γ' Δ)
  (a : v080436 D Γ 𝓕) (a' : v080436 D' Γ' 𝓕') (b : v080436 E Δ 𝓖) {W : Set (w295602 E.n ℝ)} {Z : Set (w295602 D.n ℝ)} {V : Set (w295602 D'.n ℝ)}
include g a' b
theorem w741610 (w : w810138.F.v556251 E.X 𝓖 W) (u : x ∈ D.X) : w810138.F.v556251 D'.X 𝓕' (v276258 e x W) := by
  obtain ⟨c, d⟩ := w844588.1 ((b.cl W).1 w).1
  refine (a'.cl _).2 ⟨w844588.2 ⟨fun y t => ((w719340 h x y).1 (c t)).2, fun y t n => ?_⟩, w341202.2 fun β m y t => ?_⟩
  · obtain ⟨f, f1, f2, w207706⟩ := d _ ((w719340 h x y).2 ⟨u, t⟩) n
    exact ⟨_, w340454 h v.ch f1 u, f2, fun s k => w207706 _ k⟩
  · have := b.v308409 w ((g _).2 ⟨1, one_mem _, β, m, rfl⟩) t
    rwa [w055416, v834731] at this
theorem v233583 (s : w733592 E.L E.y₀ Δ W) (f : w810138.F.w989219 D'.X 𝓕' V) (l : V ⊆ v276258 e x W) (u : y ∈ V) :
    ∃ G, E.w668408 G (w426023 e x y) ∧ W = w059429 Δ (E.v460018 G (w426023 e x y)) ∧ V ⊆ w059429 Γ' (D'.v460018 (w595371 e G) y) := by
  obtain ⟨_, ⟨G, ⟨t, m, k⟩, rfl⟩, z⟩ := a'.gen V f _ ((to_countable {G | ∃ t, E.w668408 G (w426023 e x t) ∧
    W = w059429 Δ (E.v460018 G (w426023 e x t))}).image fun G => w059429 Γ' (v276258 e x (v232593 E.L E.y₀ G))) (by
      rintro _ ⟨G, ⟨t, m, -⟩, rfl⟩
      simp only [(w405687 m).2, (w697107 h m).2]
      exact (a'.w384715 _ _ (w697107 h m).1).1.1) fun t w =>
    let ⟨G, m, k⟩ := b.w002797 v s (l w); ⟨_, ⟨G, ⟨t, m, k⟩, rfl⟩, w828154 _ _ ⟨m.1, m.2.2⟩⟩
  obtain ⟨β, i, r, w, rfl⟩ := z u
  have j := (g _).2 ⟨1, one_mem _, β, i, rfl⟩
  obtain ⟨G', c, d⟩ := w459572 v.lv (b.g1 j) m.2.1
  have o : ∀ r, w426023 e x r ∈ v232593 E.L E.y₀ G → w426023 e x (v089970 β r) ∈ v232593 E.L E.y₀ G' := fun r w =>
    d.le ⟨_, w, by rw [w055416, v834731]⟩
  have m' : E.w668408 G' (w426023 e x (v089970 β r)) := ⟨(o r w).1, c, (o r w).2⟩
  refine ⟨G', m', by rw [k, ← (w405687 m').2, ← d, w471515 j, (w405687 m).2], z.trans ?_⟩
  rw [← (w697107 h m').2, ← (w405687 m').2]
  exact (w471515 i _).ge.trans (w253176 fun _ ⟨r, w, k⟩ => k ▸ o r w)
include a
theorem w508553 (z : w810138.F.v556251 D.X 𝓕 Z) (w : w810138.F.v556251 D'.X 𝓕' V) : w810138.F.v556251 E.X 𝓖 (w279451 e Z V) := by
  obtain ⟨c, d⟩ := w844588.1 ((a.cl Z).1 z).1
  obtain ⟨c', d'⟩ := w844588.1 ((a'.cl V).1 w).1
  refine (b.cl _).2 ⟨w844588.2 ⟨fun _ ⟨x, s, y, t, k⟩ => k ▸ (w719340 h x y).2 ⟨c s, c' t⟩, fun p t n => ?_⟩,
    w341202.2 fun γ m _ ⟨x, s, y, t, k⟩ => ?_⟩
  · obtain ⟨x, y, rfl⟩ := w133794 e p
    rcases not_and_or.1 (mt w299174.2 n) with n | n
    · obtain ⟨f, f1, f2, w207706⟩ := d x ((w719340 h x y).1 t).1 n
      exact ⟨_, w397338 h v.ch f1, by rwa [w243096], fun _ ⟨r, s, _, _, k⟩ => by rw [k, w243096]; exact w207706 r s⟩
    · obtain ⟨f, f1, f2, w207706⟩ := d' y ((w719340 h x y).1 t).2 n
      exact ⟨_, w971959 h v.ch f1, by rwa [w878830], fun _ ⟨_, _, r, s, k⟩ => by rw [k, w878830]; exact w207706 r s⟩
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    exact ⟨_, a.v308409 z i s, _, a'.v308409 w j t, k ▸ w055416 _ _ _ _⟩

end w581521.v405338

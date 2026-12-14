import P.M30945

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N

theorem w325830 (G : w486896) (l : w326116) (k : w582045) (b : w920562) (ju : w704043) (w636601 : w718683) : w179945 := fun g =>
    w143928.mono (w143928.v873474 (w143928.v873474 (w143928.v873474 (b.w043067 g) (b.w817102 g)) (ju g)) (w636601 g))
    fun M M0 ⟨⟨⟨⟨c, 𝒯, hg⟩, ha⟩, ju⟩, w636601⟩ r 𝔲 D g₁ r₁ V ε hV hε => by
  classical
  have w841755 := b.w860498 g r M c 𝒯 hg
  have hs := (ha r 𝔲 D).1
  obtain ⟨c₁, _, hg₁⟩ := (b.w043067 g₁).choose_spec.2 _ (b.w043067 g₁).choose_spec.1 dvd_rfl
  have c0 := lt_min hg.red.1 hg₁.red.1
  obtain ⟨Γ, hΓ⟩ := w841755.fin
  obtain ⟨⟨𝒮, s0, s1⟩, s2⟩ := b.w404797 g r M c 𝒯 hg 𝔲 D
  have := s0.fintype
  obtain ⟨N₀, w109143⟩ := w492873 G l D.symm g₁ r₁
  obtain ⟨B, hB⟩ : ∃ B, ∀ U (T : w300491 (g₁ + g + (r₁ + r))), w439201 U T < B ∧ w928543 U T < B := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  have w370917 : ∀ γ : Γ.filter w419489, w419489 γ.1 := fun γ => (Finset.mem_filter.1 γ.2).2
  choose Z w512847 using fun (γ : Γ.filter w419489) (Z : 𝒮) => w567340 G l w841755 Z.1 (w370917 γ)
  choose C hC using fun x : (Γ.filter w419489 × 𝒮) × Fin B × Fin B => w829193 G l k b M0 hg (ha r 𝔲 D)
    (w607611 G b hg D (w370917 x.1.1) hV).1 (Z x.1.1 x.1.2) g₁ r₁ c0 hε x.2.1 x.2.2
  refine ⟨(∑ x, C x) * (1 + N₀ : ℕ) ^ ε, fun s hs' n N S w966260 h1 h2 h3 => ?_⟩
  obtain ⟨γ₁, r1, r2⟩ := (l.w176739 g₁ r₁).2.2.2.2.2.2 _ (fun τ h => (hg₁.red.2 τ h).imp fun _ => w506890 c0 (min_le_right _ _)) s hs'
  rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul] at h3
  obtain ⟨x, S', t1, t2, w823203⟩ := w546767 C (fun x p => ∃ q ∈ w982834 g r, w478944 (D.θ p) (D.θ q) ∧ v089970 x.1.1.1.1 q ∈ (Z x.1.1 x.1.2).v129527 ∧
      w869835 (min c c₁) (v089970 x.1.1.1.1 q) ∧ v089970 x.1.1.1.1 q ∈ v089970 x.1.1.1.1 '' V ∩ (Z x.1.1 x.1.2).Z ∧
      D.w293545 (D.v657442 (v089970 x.1.1.1.1 q)) = n ∧ ∃ 𝔥, w668408 𝔥 (w228578 (v089970 γ₁.1 s) (v089970 x.1.1.1.1 q)) ∧ w117227 𝔥 ((1 + N₀) * N) ∧
        w439201 (v015092 𝔥) (w228578 (v089970 γ₁.1 s) (v089970 x.1.1.1.1 q)) = x.2.1 ∧ w928543 (v015092 𝔥) (w228578 (v089970 γ₁.1 s) (v089970 x.1.1.1.1 q)) = x.2.2 ∧
        ∀ T ∈ w982834 g r, w668408 𝔥 (w228578 (v089970 γ₁.1 s) T) → T ∈ D.v657442 (v089970 x.1.1.1.1 q)) (fun p hp => by
    obtain ⟨a1, a2, 𝔥, a3, w560602, w531508⟩ := h1 p hp
    have m := w368519 hV a1
    obtain ⟨Y, w747348, w583709⟩ := s1 p m
    obtain ⟨w462446, -, -, _, -, w810668⟩ := s2 Y p w583709
    obtain ⟨-, n1, -, w570428⟩ := ((l.w556812 g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, w087246, w105579⟩ : ∃ q ∈ v460018 (v482476 g 𝔲) p, q ∈ Y.Z :=
      ⟨_, w570428.ge ⟨_, (w810668.self_of_nhdsWithin m).1, rfl⟩, (w810668.self_of_nhdsWithin m).2⟩
    obtain ⟨γ, g1, g2⟩ := (l.w176739 g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => w506890 c0 (min_le_left _ _)) q w087246.1
    obtain ⟨γ', w731638, w969539, w120277⟩ := (hΓ γ g1).2
    have w393090 := w893910 G l (w822929 l w120277) w087246.1
    have w002667 : v089970 γ'.1 (v089970 (γ'⁻¹ * γ).1 q) = v089970 γ.1 q := by
      rw [← w963817 G l (w822929 l w120277) w969539 w087246.1, mul_inv_cancel_left]
    have w817409 := (D.sep p m _ w393090).2 ⟨_, w120277, q, w087246, rfl⟩
    have w029795 := w512847 ⟨γ', Finset.mem_filter.2 ⟨w731638, w969539⟩⟩ ⟨Y, w747348⟩ _ w120277 q ⟨w462446 w087246, w105579⟩
    rw [mul_inv_cancel_left] at w029795
    have cl := (hs.sub _ (hs.least p m).1.1).1.1
    have e1 : D.v657442 (v089970 γ.1 q) = v089970 γ.1 '' D.v657442 p := by
      rw [((w636601 r 𝔲 D V hV q w087246.1).2 γ g1).2.1, ((w636601 r 𝔲 D V hV p m).1 q w087246.1 ((D.sep p m q w087246.1).2 (w884074 _ w087246))).1]
    obtain ⟨w206272, d1, d2⟩ := w109143 𝔥 _ N a3 w560602
    obtain ⟨δ, d3, -, w485701⟩ := (l.w055765 g₁ r₁ g r).2.1 γ₁ γ r1 g1
    obtain ⟨w650061, w531433⟩ := w648601 G δ w206272
    have w644158 := (d2 s hs' q w087246.1).2 ⟨p, ((l.w077218 g r _ p n1).2.1 q w087246).2.1.ge (w529582 _ m), a3⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨w731638, w969539⟩⟩, ⟨Y, w747348⟩), ⟨_, (hB (v015092 w650061) (w228578 (v089970 γ₁.1 s) (v089970 γ.1 q))).1⟩,
      ⟨_, (hB (v015092 w650061) (w228578 (v089970 γ₁.1 s) (v089970 γ.1 q))).2⟩), _, w393090, w817409, ?_⟩
    rw [w002667, e1]
    refine ⟨w029795.1, g2, ⟨⟨_, w418514 hV a1 w393090 w817409, w002667⟩, w029795.2⟩, (w607611 G b hg D g1 cl).2.2.trans a2, w650061,
      w485701 s hs' q w087246.1 ▸ ((w120770 G l d3 w531433).2.2 _ w644158.1).2.1 w644158, w622667 ((w120770 G l d3 w531433).1 _ d1) (by nlinarith), rfl, rfl,
      fun T hT h => ?_⟩
    have f1 := w893910 G l (w208700 l g1) hT
    have f2 := w303234 G l (w208700 l g1) hT
    rw [inv_inv] at f2
    have w207706 := ((w120770 G l (w208700 l d3) (w066414 δ w531433)).2.2 _ h.1).2.1 h
    rw [← f2, ← w485701 s hs' _ f1, w303234 G l d3 (((l.w055765 g₁ r₁ g r).1 _ _).1.2 ⟨hs', f1⟩)] at w207706
    obtain ⟨T', w816711, w337210⟩ := (d2 s hs' _ f1).1 w207706
    exact ⟨_, w418514 cl (w531508 T' w816711.1 w337210) f1 (w203803 ((D.sep _ f1 _ w816711.1).2 (w884074 _ w816711))), f2⟩) h3
  choose! q w087246 w105579 w358612 w862949 using t2
  obtain ⟨T, u1, w780697, w991243, u4, w801816⟩ := hC x _ r2 n _ (S'.image fun p => v089970 x.1.1.1.1 (q p)) (Nat.mul_pos (by omega) w966260)
    (Finset.forall_mem_image.2 w862949) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (t1 hp) p' (t1 hp') (by
        obtain ⟨a, a0, a1⟩ := w105579 p hp
        obtain ⟨a', a2, a3⟩ := w203803 (w105579 p' hp')
        rw [← w303234 G l (w370917 x.1.1) (w087246 p' hp'), ← show _ = v089970 _ (q p') from e, w303234 G l (w370917 x.1.1) (w087246 p hp), a1,
          smul_smul] at a3
        exact ⟨_, mul_ne_zero a2 a0, a3⟩)])
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 u1
  exact ⟨p, t1 hp, ((w636601 r 𝔲 D V hV p (w368519 hV (h1 p (t1 hp)).1)).1 _ (w087246 p hp) (w105579 p hp)).2 (((w636601 r 𝔲 D V hV _ (w087246 p hp)).2
    _ (w370917 x.1.1)).2.2 (e ▸ ju r 𝔲 D _ _ T (w607611 G b hg D (w370917 x.1.1) hV).1 w780697 (e ▸ w358612 p hp) w991243 u4 w801816))⟩
end w228282

import P.M86732
import P.M83979

set_option autoImplicit false
noncomputable section
namespace w837530.v795985
open Matrix w581521 w175273 Set Module
open w175273.w892357 hiding up
open w810138 (w478944)
open w810138.F (w357546 v827334 w937705 v807956)
open w228282.v542856 (w042137 w418514)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r M : ℕ} {D : w194980 n} {μ₀ : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} {Γ : Subgroup (w473129 n)}

theorem w228561 {A : Type} {X : Set A} {𝓕 𝓖 : Set (A → ℂ)} (e : w810138.F.v556251 X 𝓕 = w810138.F.v556251 X 𝓖) :
    w810138.F.w989219 X 𝓕 = w810138.F.w989219 X 𝓖 ∧ w810138.F.dim X 𝓕 = w810138.F.dim X 𝓖 ∧ (w937705 X 𝓖 → w937705 X 𝓕) := by
  have e1 : w810138.F.w989219 X 𝓕 = w810138.F.w989219 X 𝓖 := by unfold w810138.F.w989219; rw [e]
  have e2 : w810138.F.v043199 X 𝓕 = w810138.F.v043199 X 𝓖 := by unfold w810138.F.v043199; rw [e1]
  exact ⟨e1, by unfold w810138.F.dim; rw [e2], fun n => ⟨by rw [e]; exact n.empty, by rw [e]; exact n.union, by rw [e]; exact n.wf,
    by rw [e2]; exact n.bdd⟩⟩
theorem w938053 (e : v200799 D μ₀ r B 𝔲) : ∀ μ ∈ w175273.v202846 D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
theorem w504903 : w175273.v232593 D μ₀ ⊤ = w175273.v202846 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => w581521.L.w395428.2 fun _ => trivial
theorem v233583 (w603763 : w594480) (p : μ₀ ∈ w175273.w715738 D) (e : v200799 D μ₀ r B 𝔲) (gp : e.v854328 M Γ) {κ : Type} [Fintype κ] {θ : B.P r → κ → ℂ} {𝒯}
    (w457948 : v827334 (B.X r) θ 𝒯) (par : ∀ x ∈ B.X r, ∀ z ∈ B.X r, w478944 (θ x) (θ z) ↔ z ∈ w892357.w059429 M (v460018 (w228282.v482476 g 𝔲, ⊥) x))
    (sf : ∀ x ∈ B.X r, x ∈ v460018 (w228282.v482476 g 𝔲, ⊥) x) (cS : w810138.F.v556251 (B.X r) (w357546 θ) (w892357.w059429 M (e.σ '' w175273.v202846 D μ₀)))
    (w131841 : ∀ W, w810138.F.v556251 (w175273.v202846 D μ₀) (w357546 fun μ => θ (e.σ μ)) W → w810138.F.v556251 (w175273.v202846 D μ₀) (w414667 D μ₀) W)
    (w095070 : ∀ W, w810138.F.v556251 (w175273.v202846 D μ₀) (w175273.w382262 D μ₀ Γ) W → w810138.F.v556251 (w175273.v202846 D μ₀) (w357546 fun μ => θ (e.σ μ)) W) :
    v827334 (w175273.v202846 D μ₀) (fun μ => θ (e.σ μ)) 𝒯 ∧
      w810138.F.v556251 (w175273.v202846 D μ₀) (w175273.w382262 D μ₀ Γ) = w810138.F.v556251 (w175273.v202846 D μ₀) (w357546 fun μ => θ (e.σ μ)) := by
  have m := w938053 e
  have hl := (((w603763 _ D μ₀ p Γ gp.1).1 (w175273.v202846 D μ₀)).1 ⟨∅, empty_subset _, by simp⟩).2
  refine ⟨⟨fun μ u => w457948.ne _ (m μ u), fun μ u => w457948.w344779 _ (m μ u), fun x x0 x1 w838305 => ?_⟩, funext fun W => propext ⟨w095070 W, fun c =>
    ((w603763 _ D μ₀ p Γ gp.1).1 W).2 ⟨w131841 W c, Subset.antisymm (fun y ⟨x, u, q⟩ =>
      have v := hl.le ⟨x, w042137 c u, q⟩
      (w418514 c (w042137 c u) v ((par _ (m x (w042137 c u)) _ (m y v)).2 ((gp.2.2 x (w042137 c u) y v).2.2 q))).2 u)
        fun x u => ⟨x, u, v568754.w056879 x⟩⟩⟩⟩
  obtain ⟨τ, t, s, s0, rfl⟩ := w457948.image x x0 x1 fun k P h z => w838305 k P h fun μ u => z _ (m μ u)
  obtain ⟨T, T1, w074002⟩ := cS
  have o : τ ∈ w892357.w059429 M (e.σ '' w175273.v202846 D μ₀) := w074002.ge ⟨t, fun f v => by
    obtain ⟨k, P, h, -, rfl⟩ := T1 v
    have := w838305 k P h fun μ u => (w074002.le (w884074 ⟨μ, u, rfl⟩)).2 _ v
    rwa [w228282.w145791 h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)] at this⟩
  obtain ⟨γ, b, δ, b', _, ⟨μ, u, rfl⟩, q⟩ := o
  obtain ⟨s', w906271, e'⟩ := (par _ (m μ u) _ t).2 ⟨γ, b, δ, b', _, sf _ (m μ u), q⟩
  exact ⟨μ, u, s * s', mul_ne_zero s0 w906271, by rw [e', mul_smul]⟩
theorem w587595 : w228282.w642562.w886607 (⊥ : w228282.Sub r) := fun S u => by rw [show S = 0 from u]; exact isSymm_zero
def w220675 (a : w481439) (e : v200799 D μ₀ r B 𝔲) : v200799 D.v906890 μ₀ r B ⊥ :=
  ⟨e.ρ, e.α, e.σ, ⟨w587595, fun _ => ⟨fun h => ⟨0, zero_mem _, ((LieSubalgebra.mem_bot _).1 (w163321 a ⊥ h)).trans (map_zero _).symm⟩,
    fun ⟨x, u, h⟩ => by rw [h, show x = 0 from u, map_zero]; exact zero_mem _⟩⟩, e.w059037, e.inj, e.pt, e.col, e.w502884⟩
theorem w729383 (a : w481439) (w318025 : w262357) {x z : B.P r} (hp : x ∈ B.X r) (v : z ∈ v460018 (w228282.v482476 g (⊥ : w228282.Sub r), ⊥) x) : z = x := by
  obtain ⟨v1, v2⟩ := (w251867 a w318025 w587595 hp).1 v
  obtain ⟨S, s1, s2⟩ := (((a.l.w556812 g r).2.2 _ hp.1).2.2.2.2.2 _ w587595).2.2.2.le v1
  have : S = 0 := by simpa [w228282.w821985] using s1
  exact Prod.ext (by rw [s2, this]; simp [w228282.v394629]) v2

theorem w283628 (a : w481439) (w318025 : w262357) (w925231 : w006228) (l1 : w436873) (emb : w420961) (w377185 : w390190) (w603763 : w594480) (grp : w993993) (w131841 : w549248) (w095070 : w772392)
    (mod : w282578) (alg : w809032) (w914363 : w918180) (p : μ₀ ∈ w175273.w715738 D) : ∃ Γ₀, w175273.v724242 D μ₀ Γ₀ ∧
      w937705 (w175273.v202846 D μ₀) (w175273.w382262 D μ₀ Γ₀) ∧ w937705 (w175273.v202846 D μ₀) (w175273.w382262 D.v906890 μ₀ Γ₀) ∧ ∃ c, ∀ W,
        w810138.F.v556251 (w175273.v202846 D μ₀) (w175273.w382262 D μ₀ Γ₀) W → w810138.F.w989219 (w175273.v202846 D μ₀) (w175273.w382262 D.v906890 μ₀ Γ₀) W →
          w810138.F.dim (w175273.v202846 D μ₀) (w175273.w382262 D.v906890 μ₀ Γ₀) W = w810138.F.dim (w175273.v202846 D μ₀) (w175273.w382262 D μ₀ Γ₀) W + c := by
  classical
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := v568754.w499190 (v568754.w499190 (v568754.w499190 (w914363 g) (grp n D μ₀ p g r B 𝔲 e)) (v568754.w499190 (w131841 g) (w095070 g)))
    (v568754.w499190 (v568754.w499190 (mod g) (alg g)) (a.b.w866508 g))
  have w894543 := dvd_mul_right 3 M
  obtain ⟨⟨⟨w914363, Γ₀, gp⟩, w131841, w095070⟩, ⟨mod, alg⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨_, θ, 𝒯, bs⟩ := w925231 B.D _ (mul_pos three_pos M0) w894543
  obtain ⟨l1, w079641⟩ := l1 g r B
  have sf := fun 𝔲 y x h => ((w079641 _ _).2 (l1 𝔲 y x h).2.1).1
  have K : ∀ (D : w194980 n) 𝔲 (e : v200799 D μ₀ r B 𝔲) (𝒟 : w228282.v974137 g r (3 * M) 𝔲), μ₀ ∈ w175273.w715738 D → e.v854328 (3 * M) Γ₀ →
      ((∃ 𝒯, v827334 (w175273.v202846 D μ₀) (fun μ => w228768 𝒟.θ θ (e.σ μ)) 𝒯) ∧
        w810138.F.v556251 (w175273.v202846 D μ₀) (w175273.w382262 D μ₀ Γ₀) = w810138.F.v556251 (w175273.v202846 D μ₀) (w357546 fun μ => w228768 𝒟.θ θ (e.σ μ))) ∧
      ∀ μ ∈ w175273.v202846 D μ₀, v460018 (w228282.v482476 g 𝔲, ⊥) (e.σ μ) ⊆ e.σ '' w175273.v202846 D μ₀ := fun D 𝔲 e 𝒟 p gp => by
    obtain ⟨⟨w942810, w457948⟩, par⟩ := mod r 𝔲 𝒟 w894543 B _ _ _ bs
    have d3 := (w377185 n D μ₀ p g r B 𝔲 e).2.2.1 ⊤ fun _ _ _ _ => trivial
    rw [w504903] at d3
    obtain ⟨w456038, w475049, w303567⟩ := d3 μ₀ (mem_connectedComponentIn p)
    have cS := (alg r 𝔲 𝒟 w894543 B _ _ _ bs _ _ ((w079641 _ _).1 w456038).1 (w475049 le_top)).1.1
    rw [w303567] at cS
    obtain ⟨w087246, w105579⟩ := v233583 w603763 p e gp w457948 par (sf 𝔲 e.w419095.1) cS (w131841 r 𝔲 𝒟 w894543 B _ _ _ bs n D μ₀ e Γ₀ p gp)
      (w095070 r 𝔲 𝒟 w894543 B _ _ _ bs n D μ₀ e Γ₀ p gp)
    refine ⟨⟨⟨_, w087246⟩, w105579⟩, fun μ u => ?_⟩
    obtain ⟨w456038, w475049, w303567⟩ := d3 μ u
    have := (((w079641 _ _).2 (l1 𝔲 e.w419095.1 _ (w938053 e μ u)).2.1).2.2.2 _ ((w079641 _ _).1 w456038).1).2.1
    rw [inf_eq_left.2 (show (w228282.v482476 g 𝔲, ⊥) ≤ e.w573261 ⊤ from ⟨w475049 le_top, bot_le⟩)] at this
    exact this.le.trans (inter_subset_right.trans w303567.le)
  have m := w938053 e
  obtain ⟨𝒟⟩ := mu r 𝔲 e.w419095.1
  obtain ⟨w727538⟩ := mu r ⊥ w587595
  obtain ⟨⟨⟨w085098, m₁⟩, e₁⟩, w₁⟩ := K D 𝔲 e 𝒟 p gp
  obtain ⟨⟨⟨w763775, m₀⟩, e₀⟩, -⟩ := K D.v906890 ⊥ (w220675 a e) w727538 p ⟨gp.1, gp.2.1, fun μ u μ' u' => ⟨(gp.2.2 μ u μ' u').1,
    (Eq.to_iff (congrArg (fun Z => e.σ μ' ∈ w892357.w059429 (3 * M) Z) (eq_singleton_iff_unique_mem.2
      ⟨sf ⊥ w587595 _ (m μ u), fun z v => w729383 a w318025 (m μ u) v⟩))).trans (gp.2.2 μ u μ' u').1⟩⟩
  change v827334 (w175273.v202846 D μ₀) (fun μ => w228768 w727538.θ θ (e.σ μ)) w763775 at m₀
  change w810138.F.v556251 (w175273.v202846 D μ₀) (w175273.w382262 D.v906890 μ₀ Γ₀) = w810138.F.v556251 (w175273.v202846 D μ₀) (w357546 fun μ => w228768 w727538.θ θ (e.σ μ)) at e₀
  refine ⟨Γ₀, gp.1, (w228561 e₁).2.2 (a.G.f.w602140 _ _ _ _ _ m₁).1, (w228561 e₀).2.2 (a.G.f.w602140 _ _ _ _ _ m₀).1, finrank ℚ 𝔲, fun W c w => ?_⟩
  have hl := (((w603763 _ D μ₀ p Γ₀ gp.1).1 W).1 c).2
  rw [(w228561 e₀).1] at w
  rw [e₁] at c
  rw [(w228561 e₀).2.1, (w228561 e₁).2.1]
  obtain ⟨t₀, g₀⟩ := w455979 a.G a.k m₀
  obtain ⟨t₁, g₁⟩ := w455979 a.G a.k m₁
  obtain ⟨s, c'⟩ := ((a.G.f.w177008 _ _ _ _).1 W c).1
  obtain ⟨_, _, K, -, w475049, w303567, -, -, w629055⟩ := w228282.w881357 (s ∪ (t₀ ∪ t₁))
  simp only [Finset.coe_union, Set.union_subset_iff] at w629055
  obtain ⟨q, w087246, w105579⟩ := (a.G.f.w508321 _ _ _ _ _ m₀).1 W K w (Set.countable_coe_iff.1 w303567)
  have hq := (w105579 w087246).1
  obtain ⟨w413276, w565278⟩ := (w914363 r 𝔲 𝒟 w894543 B _ _ _ bs).2.1 K
  obtain ⟨w904834, w261417⟩ := (w914363 r ⊥ w727538 w894543 B _ _ _ bs).2.1 K
  have lo : ∀ {κ : Type} (Θ : B.P r → κ → ℂ), ∀ μ ∈ w175273.v202846 D μ₀,
      μ ∈ v807956 (w175273.v202846 D μ₀) (fun μ => Θ (e.σ μ)) K q ↔ e.σ μ ∈ v807956 (B.X r) Θ K (e.σ q) := fun Θ μ u =>
    ⟨fun h => ⟨m μ u, by rintro _ ⟨k, P, p1, p2, rfl⟩ z; exact h.2 _ ⟨k, P, p1, p2, rfl⟩ z⟩,
      fun h => ⟨u, by rintro _ ⟨k, P, p1, p2, rfl⟩ z; exact h.2 _ ⟨k, P, p1, p2, rfl⟩ z⟩⟩
  have i0 := w228282.w540491 ((w904834 _).2 ⟨w228282.w434812 _ _ _ (e.σ q), fun x u z v => (w729383 a w318025 u.1 v).symm ▸ u⟩) (w228282.w930791 _ _ (m q hq))
  have w674330 := w228282.w540491 ((w413276 _).1 (w228282.w434812 _ _ _ (e.σ q))).1 (w228282.w930791 _ _ (m q hq))
  have j : v807956 (w175273.v202846 D μ₀) (fun μ => w228768 w727538.θ θ (e.σ μ)) K q ⊆ v807956 (w175273.v202846 D μ₀) (fun μ => w228768 𝒟.θ θ (e.σ μ)) K q :=
    fun μ u => (lo _ μ u.1).2 (w674330 (i0 ((lo _ μ u.1).1 u)))
  have j' := w228282.w540491 (w228282.w467120 (Subfield.closure_le.2 w629055.1) c') w087246
  have r1 := (w565278 _ (m q hq)).2.2 fun z v => by
    obtain ⟨μ, u, rfl⟩ := w₁ q hq v
    exact i0 ((lo _ μ u).1 (w105579 (hl.le ⟨q, w087246, (gp.2.2 q hq μ u).2.1 (w884074 v)⟩)))
  have w575353 := w261417 _ (m q hq)
  have d0 := (g₀ K w475049 w629055.2.1 q hq).2
  have d1 := (g₁ K w475049 w629055.2.2 q hq).2
  rw [← w105579.antisymm (j.trans j')] at d0
  rw [← (w105579.trans j).antisymm j'] at d1
  rw [finrank_bot, add_zero] at w575353
  exact d0.trans ((w575353.1.antisymm w575353.2.1).trans (r1.trans (congrArg (· + _) d1.symm)))

end w837530.v795985

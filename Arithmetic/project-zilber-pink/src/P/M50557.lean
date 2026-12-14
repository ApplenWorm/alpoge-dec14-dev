import P.M36006
import P.M58855
import P.M93264
import P.M52174

set_option autoImplicit false
noncomputable section
namespace w228282.w018871
open w810138 Matrix MvPolynomial w056784
open w299695 (w524132 E w981314 w042895 Le v791119 w938564 w633640 w848451 w579519)
open w810138.w250134 (w418758)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

attribute [local irreducible] w228282.co w299695.E
theorem w442403 (G : w486896) (l : w326116) (k : w582045) (b : w920562) (w113447 : w697402) (p1 : w250134.w047994) (fx : w299695.w409063) (bl' : w384032) (up : w335341) (al : w585717)
    (low : w687506) : w369628 := by
  intro g r j M M' e R ω V L w127315 L' w387013 w269440 w595790 hj a1 a2 a3 w560602 w531508 w142267 eq a7 sV w285140 w001209
  classical
  have hM := L'.good.w441847.1
  obtain ⟨⟨𝒯, w097175⟩, -⟩ := b.w409611 g r M _ _ L.good
  obtain ⟨⟨w873730, w427453⟩, -⟩ := b.w409611 (g * j) (r * j) M' _ _ (w387013 j le_rfl).good
  have w841755 := b.w860498 g r M' _ _ L'.good
  obtain ⟨π, hπ⟩ := (bl' g r j M').1
  obtain ⟨ι, hι⟩ := (bl' g r j M).2 M' hM w269440
  obtain ⟨w687516, c₀, I, ind, hf⟩ := v072991 G w097175 sV w285140
  choose f f1 f2 w207706 using hf
  choose y₀ f2 using f2
  obtain ⟨h1, h2⟩ := w849119 (d := e) Finset.univ (f := fun c y => f c fun o => o.elim (y₀ c none) y) fun c _ => ⟨by
    convert (f1 c).v121055 fun o => o.elim (Sum.inl (y₀ c none)) Sum.inr using 3
    ext o; cases o <;> rfl, fun i => y₀ c (some i), by convert f2 c using 2; ext o; cases o <;> rfl⟩
  obtain ⟨T₀, t₀⟩ := sV.2.1
  have sub := w228282.v542856.w042137 sV.1
  have ex : ∃ n, ∃ 𝔩 τ, w496948 𝔩 τ ∧ V ⊆ w059429 (w457624 g r M) (v460018 𝔩 τ) ∧ w457948 𝔩 τ = n := by
    obtain ⟨𝔭, -, hp⟩ := (l.w556812 g r).2.1
    exact ⟨_, 𝔭, T₀, (hp _ (sub t₀)).1.w831843 l, fun y hy => w884074 _ ((hp _ (sub t₀)).2.1.ge (sub hy)), rfl⟩
  obtain ⟨𝔩, τ₀, n1, w570428, w074350⟩ := Nat.find_spec ex
  obtain ⟨s, hs⟩ := ((G.f.w177008 _ _ _ _).1 V sV.1).1
  obtain ⟨_, _, K, -, w475049, w303567, -, -, w629055⟩ := w881357 s
  obtain ⟨A1, A2, w800264, w029086, w771673⟩ := n746359 w595790 (μ := v665522 (Fintype.card (w247873 g r M)) e) (by omega) a1 (w687516.trans w560602) w531508 a2 a3
  obtain ⟨w519884, w617143, w020316, w209388⟩ := w001209 (v665522 (Fintype.card (w247873 g r M)) e + j * w293545 M V) (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans A2)
  have w330351 := w595790.mono a7
  have u : ∀ {x} (i : ℕ), x ≤ R → x ≤ E i ω := fun i h => (h.trans a7).trans (w633640 i ω)
  have w971503 := w523663 (w330351.E 1) (u 1 w560602)
  have w643057 := w523663 (w330351.E 1) (u 1 w142267)
  obtain ⟨C1, w171972, w534748⟩ := w912468 ((w330351.E 1).E 1) ((u 1 a1).trans (w633640 1 _)) ((u 1 (w687516.trans w560602)).trans (w633640 1 _))
    ((u 1 w531508).trans (w633640 1 _))
  have w916375 : E 1 R ≤ E 1 (E 1 (E 1 ω)) := w299695.w689939 1 ((u 1 le_rfl).trans (w633640 1 _))
  have w246706 := w056784.A.w281881 (w056784.A.w145985 fx w097175 sV (ω := ω + 2) (by omega) (w056784.A.w992178.mono w285140 (by omega)))
    (w523663 w330351 (w560602.trans a7)).1
  choose! Φ w143137 w864767 using fun W (h : W ∈ w617143.toFinset.filter fun W => w309973 M' W + w293545 M' W < (j * w457948 𝔩 τ₀ : ℕ)) =>
    have o := w617143.mem_toFinset.1 (Finset.mem_filter.1 h).1
    elim w113447 G.f.w514454 p1 (((w330351.E 1).E 1).E 1) hM w841755 (eq.mono ((w633640 1 R).trans w916375)) (A1.trans w916375) hπ hι (c₀ := c₀) (I := I) w246706
      (w056784.A.w281881 (w056784.A.w145985 fx w427453 o.1 (ω := ω + 2) (by omega) (w056784.A.w992178.mono (w209388 W o) (by omega)))
        (w523663 w330351 (w142267.trans a7)).1) w971503.2.1 w971503.2.2 w643057.2.2 C1 w171972 w534748 K fun p hp hW hi => by
      have x1 := low g r j M M' V K c₀ I _ p L w127315 L' w387013 w269440 sV w303567 w475049 (w467120 (Subfield.closure_le.2 w629055) hs)
        (fun w431854 τ x y => w074350.le.trans (Nat.find_min' ex ⟨w431854, τ, x, y, rfl⟩)) hp hi
      have w838305 := w788870 G l (w387013 j le_rfl) (w228282.v542856.w042137 o.1.1) hW
      have w862646 := (Finset.mem_filter.1 h).2
      omega
  obtain ⟨w997924, w693812⟩ := w849119 _ w143137
  have D1 := w354734 ((((w330351.E 1).E 1).E 1).E 2) (w633640 2 _) (c := (w617143.toFinset.filter
      fun W => w309973 M' W + w293545 M' W < (j * w457948 𝔩 τ₀ : ℕ)).card) (by
      rw [w579519, w579519, w579519]
      exact (((Finset.card_filter_le _ _).trans (Set.ncard_eq_toFinset_card _ w617143).ge).trans w020316).trans (w633640 _ _))
    (n := Fintype.card (w247873 g r M)) (by rw [w579519, w579519, w579519]; exact u _ w560602) (e := e) (by rw [w579519, w579519, w579519]; exact u _ a2)
  rw [show E 1 (E 2 (E 1 (E 1 (E 1 ω)))) = E 6 ω by rw [w579519, w579519, w579519, w579519]] at D1
  generalize Finset.card _ * (_ * E 2 _) = D at w997924 D1
  by_contra hn
  obtain ⟨p, x1, w838305, w862646⟩ := v113546 G l k b bl' al L L' w387013 hι n1 w570428 K (y := fun T i => F.v343061 (co M) c₀ T (I i))
    (ok := fun T => co M T c₀ ≠ 0 ∧ ∏ c, f c (fun o => o.elim (y₀ c none) fun i => F.v343061 (co M) c₀ T (I i)) ≠ 0)
    (fun φ w223984 y2 => by
      obtain ⟨w501625, w822701⟩ := w849119 (d := Fintype.card (w247873 g r M) * e + D) Finset.univ
        (f := fun c : Bool => cond c (fun y => ∏ c, f c fun o => o.elim (y₀ c none) y) φ) fun c _ => by
          cases c
          exacts [⟨w223984.mono (Nat.le_add_left _ _), y2⟩, ⟨h1.mono (Nat.le_add_right _ _), h2⟩]
      simp only [Fintype.prod_bool, cond_true, cond_false, Finset.card_univ, Fintype.card_bool] at w501625 w822701
      obtain ⟨Θ, t1, t2⟩ := (w501625.v121055 fun i => Sum.inr (I i)).hom c₀
      obtain ⟨T, w372155, w556408, w620099⟩ := ind _ _ w501625 w822701
      by_contra hc
      refine hn ⟨Θ, ⟨⟨_, D1, t1⟩, fun _ => trivial⟩, ⟨T, w372155, fun z => w620099 ((t2 _).1 z w556408)⟩, fun W w247127 w187560 w850106 T' w392929 =>
        by_contra fun z => hc ⟨W, w247127, w187560, w850106, Θ, _, t1, ⟨T', w392929, z⟩, fun T z => ?_⟩⟩
      obtain ⟨w087246, w105579⟩ := Classical.not_imp.1 ((t2 _).not.1 z)
      exact ⟨⟨w087246, left_ne_zero_of_mul w105579⟩, right_ne_zero_of_mul w105579⟩) j le_rfl _ w997924 w693812
  have w646542 := v477196 w113447 G.f.w514454 p1 (w595790.E 1) hM w841755 (eq.mono (w633640 1 R)) A1 hπ hι (al.1 g r M M' L L' w269440) f1 (fun c => y₀ c none)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ w687516))) _) A2 w800264 w029086 w771673
    fun i => ⟨sub (x1 i).1, (x1 i).2.2.1, fun c => ⟨w207706 c _ (x1 i).1 (x1 i).2.2.1,
      Finset.prod_ne_zero_iff.1 (x1 i).2.2.2 c (Finset.mem_univ c)⟩⟩
  rw [w579519] at w646542
  obtain ⟨W, w247127, w187560, w850106⟩ := v834982 G k b (w387013 j le_rfl) K w519884 w646542
  have w392929 := up g r j 𝔩 τ₀ p n1 fun i => (x1 i).2.1
  have w705478 : W ∈ w617143.toFinset.filter fun W => w309973 M' W + w293545 M' W < (j * w457948 𝔩 τ₀ : ℕ) :=
    Finset.mem_filter.2 ⟨w617143.mem_toFinset.2 w247127, by
      rw [Nat.mul_succ] at w862646
      generalize j * w293545 M V = a at *
      generalize j * w457948 𝔩 τ₀ = c at *
      omega⟩
  exact w838305 (Finset.prod_eq_zero w705478 (w864767 W w705478 p (fun i => ⟨(x1 i).1, (x1 i).2.2.1⟩) w187560))
end w228282.w018871

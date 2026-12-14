import P.M30047
import P.M86732

set_option autoImplicit false
noncomputable section
namespace w175273.v568754
section
open Matrix Complex w581521 w581521.L Set Module
open v805736.w446365 (w844588 v748001)
open w810138.F (v609327)
theorem w643198 {ι R : Type} [Fintype ι] [Field R] [CharZero R] {U : Submodule ℚ (ι → ℚ)} {y : ι → R} :
    y ∈ w228282.w534672 R (U : Set (ι → ℚ)) ↔ ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  unfold w228282.w534672
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ U) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
        (congrArg φ (Rat.smul_one_eq_cast R _)))).mp (U.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_zero)).mpr U.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_add _ _)).mpr (U.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft ℚ c)
  · classical
    have b := Basis.ofVectorSpace ℚ R
    rw [show y = ∑ k ∈ Finset.univ.biUnion fun i => (b.repr (y i)).support, b k • fun i => (b.repr (y i) k : R) from
      funext fun i => (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
          (by simp [Rat.smul_def, mul_comm]))]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩)
variable {n : ℕ} {D : w194980 n} {μ₀ a x : w295602 n ℂ} {Γ : Subgroup (w473129 n)} {γ : w473129 n} {G : Submodule ℚ (Fin n ⊕ Fin n → ℚ)}
theorem w221819 : Countable (Submodule ℚ (Fin n ⊕ Fin n → ℚ)) := Function.Surjective.countable
  (f := fun s : Finset (Fin n ⊕ Fin n → ℚ) => Submodule.span ℚ (s : Set (Fin n ⊕ Fin n → ℚ))) fun U => IsNoetherian.noetherian U
theorem w284597 (u : x ∈ v202846 D μ₀) :
    ∃ G, w253276 D G ∧ x ∈ v892529 D μ₀ a G ∧ ∀ G', w253276 D G' → x ∈ v892529 D μ₀ a G' → v892529 D μ₀ a G ⊆ v892529 D μ₀ a G' :=
  ⟨sInf {G | w253276 D G ∧ x ∈ v892529 D μ₀ a G}, ⟨fun y v z w => Submodule.mem_sInf.2 fun _ h => h.1.1 y (sInf_le h v) z (sInf_le h w),
    fun s m => ⟨Submodule.mem_sInf.2 fun _ h => (h.1.2 s m).1, Submodule.mem_sInf.2 fun _ h => (h.1.2 s m).2⟩⟩,
    ⟨u, w643198.2 fun φ => Submodule.mem_sInf.2 fun _ h => w643198.1 h.2.2 φ⟩,
    fun G' t m _ h => ⟨h.1, w643198.2 fun φ => Submodule.mem_sInf.1 (w643198.1 h.2 φ) G' ⟨t, m⟩⟩⟩
theorem w164686 (h : w509195 D μ₀ γ⁻¹) (u : w253276 D G) : ∃ G', w253276 D G' ∧ ac γ '' v892529 D μ₀ a G = v892529 D μ₀ a G' := by
  let L := (fromBlocks (1 : w427199 n ℚ) 0 0 (w656176 ℚ γ⁻¹)).mulVecLin
  have e : ∀ y, L y = Sum.elim (y ∘ .inl) (w656176 ℚ γ⁻¹ *ᵥ y ∘ .inr) := fun y => by simp [L, fromBlocks_mulVec]
  have k : ∀ μ, μ ∈ v892529 D μ₀ a (G.comap L) ↔ ac γ⁻¹ μ ∈ v892529 D μ₀ a G := fun μ =>
    and_congr ⟨h.v509008, fun v => w983805 γ⁻¹ μ ▸ h.mem' v⟩ (w643198.trans (.trans (forall_congr' fun φ => iff_of_eq (congrArg (· ∈ G)
      ((e _).trans (funext fun o => by
        cases o <;> simp [ac, mulVec, dotProduct, ← zsmul_eq_mul])))) w643198.symm))
  refine ⟨G.comap L, ⟨fun y v z w => ?_, fun s m => ⟨?_, ?_⟩⟩, Subset.antisymm (forall_mem_image.2 fun μ m =>
    (k _).2 ((w983805 γ μ).symm ▸ m)) fun μ m => ⟨_, (k μ).1 m, w983805 γ⁻¹ μ⟩⟩ <;> rw [Submodule.mem_comap, e]
  · simpa only [e, Sum.elim_comp_inl, Sum.elim_comp_inr, (h.v080706 ℚ).w059037] using u.1 _ v _ w
  · exact (congrArg (Sum.elim s · ∈ G) (mulVec_zero _)).mpr (u.2 s m).1
  · exact (congrArg (Sum.elim (fun _ => 0) · ∈ G) (funext fun i => Rat.cast_injective (α := ℂ) (congrFun
      ((w062741 s).symm.trans (h.v062926 (w262235 (Submodule.subset_span ⟨s, m, rfl⟩)))) i))).mpr (u.2 s m).2
variable (aut : w781405) (w603763 : w594480) (p : μ₀ ∈ w715738 D)
include aut p
theorem w284050 (u : w253276 D G) : w032288 D (v892529 D μ₀ a G) := fun s c x m => ⟨((aut _ D μ₀ p).2.1 x m.1).1 s (w262235 c), by
  let j := (fromRows (0 : w427199 n ℂ) (1 : w427199 n ℂ)).mulVecLin
  have e : ∀ y, j y = Sum.elim (0 : w295602 n ℂ) y := fun y => by simp [j, fromRows_mulVec]
  rw [show Sum.elim a ((1 + ad D.L ℂ s) *ᵥ x) = Sum.elim a x + j (ad D.L ℂ s *ᵥ x) by
    rw [e, add_mulVec, one_mulVec]; ext o; cases o <;> simp]
  refine add_mem m.2 ((Submodule.span_le (p := Submodule.comap (j ∘ₗ toLin' (ad D.L ℂ s) ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr)
    (w228282.w534672 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))))).2 ?_ m.2 :)
  rintro _ ⟨y, b, rfl⟩
  refine ((Submodule.span_le (p := Submodule.comap (j ∘ₗ (mulVecBilin ℂ ℂ).flip (v508012 ℂ (y ∘ .inr)) ∘ₗ w447472 D.L ℂ)
    (w228282.w534672 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))))).2 ?_ c :)
  rintro _ ⟨z, d, rfl⟩
  refine Submodule.subset_span ⟨_, u.1 _ (u.2 z d).2 y b, (((congrArg j (w030104 z _)).trans (e _)).trans (funext fun o => ?_)).symm⟩
  cases o
  · exact ((congrArg (fun A => ((A *ᵥ _) _ : ℚ) : w427199 n ℚ → ℂ) w611040).trans (by simp)).symm
  · rfl⟩
theorem w602633 {S} : w924124 D μ₀ Γ a S ↔ ∃ G, w253276 D G ∧ (v892529 D μ₀ a G).Nonempty ∧ S = v609327 ac Γ (v892529 D μ₀ a G) :=
  exists_congr fun _ => and_assoc.symm.trans (and_congr_right fun u => by
    rw [← w576559 (w284050 aut p u)]
    exact and_congr_left fun e => e ▸ ⟨fun ⟨_, x, m, _⟩ => ⟨x, m⟩, fun ⟨x, m⟩ => ⟨x, x, m, w056879 x⟩⟩)
include w603763
theorem w861866 (n1 : w810138.F.w966260) (w570428 : w810138.F.v461021) (w705934 : w810138.F.w537396) {a₁ : w295602 n ℂ}
    (sp : ∀ Λ S, v724242 D μ₀ Λ → w924124 D μ₀ Λ a₁ S → w810138.F.w989219 (v202846 D μ₀) (w382262 D μ₀ Λ) S) {Γ₀ N} (a₀ : v724242 D μ₀ Γ₀) (a : v724242 D μ₀ Γ)
    (n0 : w810138.F.w937705 (v202846 D μ₀) (w382262 D μ₀ Γ₀)) (w586492 : v805736.w446365.v893965 (v202846 D μ₀) (w382262 D μ₀ Γ₀))
    (o : w810138.F.w485932 (v202846 D μ₀) (w382262 D μ₀ Γ₀) (w924124 D μ₀ Γ₀ a₁))
    (d : IsGreatest (w810138.F.v043199 (v202846 D μ₀) (w382262 D μ₀ Γ₀) (v202846 D μ₀)) N) :
    w228282.w924622 (v202846 D μ₀) (w382262 D μ₀ Γ) (w924124 D μ₀ Γ a₁) (Eqv D Γ) N := by
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a a₀
  have c := v738330 aut w603763 p a₀ b (l.trans inf_le_right) nm
  have c' := v738330 aut w603763 p a b (l.trans inf_le_left) nm
  have no := c.w318652 n0.wf n0.bdd
  have mv : ∀ {G}, v724242 D μ₀ G → ∀ S, w924124 D μ₀ Λ a₁ S → ∀ γ ∈ (⊤ : Subgroup G), w924124 D μ₀ Λ a₁ (ac γ.1 '' S) := fun g S h γ _ => by
    obtain ⟨U, u, t, rfl⟩ := (w602633 aut p).1 h
    obtain ⟨U', u', e⟩ := w164686 (a := a₁) (g.1 _ γ⁻¹.2) u
    refine (w602633 aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨δ, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ (g.1 _ γ.2) δ v, _, ⟨x, m, rfl⟩, by rw [w452023, w983805, w452023]⟩
    · rintro _ ⟨δ, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (g.1 _ γ⁻¹.2) δ v, x, m, rfl⟩, by simp only [← w452023]; simp [mul_assoc]⟩
  have up : ∀ {G}, Λ ≤ G → ∀ S', w924124 D μ₀ G a₁ S' ↔ ∃ S, w924124 D μ₀ Λ a₁ S ∧ S' = v609327 (fun γ : G => ac γ.1) ⊤ S := fun l S' => by
    simp only [w602633 aut p, w415444]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (w182079 l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t, by
      rw [e', e, w182079 l]⟩⟩
  have := w221819 (n := n)
  have w624511 := v805736.w446365.v540313 (c.gen n1 no w586492) ((countable_range fun U => w228282.v954721 (Eqv D Λ) (v892529 D μ₀ a₁ U)).mono
      fun _ h => h.imp fun _ e => e.2.2.2.symm) (fun S => sp Λ S b) fun x u => by
    obtain ⟨U₀, u₀, m, lt⟩ := w284597 (a := a₁) u
    refine ⟨_, ⟨(w602633 aut p).2 ⟨U₀, u₀, ⟨x, m⟩, rfl⟩, w880645 m⟩, fun S ⟨h, v⟩ => ?_⟩
    obtain ⟨U, a, -, rfl⟩ := (w602633 aut p).1 h
    obtain ⟨γ, v, y, t, e⟩ := v
    rintro _ ⟨δ, v', z, t', rfl⟩
    obtain ⟨U', a', e'⟩ := w164686 (a := a₁) (b.1 _ (inv_mem v)) a
    obtain ⟨z, w, rfl⟩ := e'.ge (lt U' a' (e'.le ⟨y, t, e.symm⟩) t')
    exact ⟨δ * γ, mul_mem v' v, z, w, (w452023 _ _ z).symm⟩
  obtain ⟨w087246, -, w358612, w862949, w343697⟩ := w705934 _ _ (fun γ : Γ => ac γ.1) ⊤ _ _ _ _ (w924124 D μ₀ Γ a₁) no c'.act c'.w590779 c'.cl (mv a)
    (up (l.trans inf_le_left)) w624511
  have op := w343697 (c.opt n1 no (mv a₀) (up (l.trans inf_le_right)) w624511 o)
  have hl := fun W h => (((w603763 _ D μ₀ p Γ a).1 W).1 h).2
  have k : ∀ {x Y}, w810138.F.v556251 (v202846 D μ₀) (w382262 D μ₀ Γ) Y → x ∈ Y → w228282.v954721 (Eqv D Γ) {x} ⊆ Y := fun c h q ⟨t, y, e⟩ =>
    (hl _ c).le ⟨t, y ▸ h, e⟩
  rw [v805736.w446365.w221617 c.cl n1 no c.act c.w590779 (v805736.w446365.w212374 c.act subset_rfl), ← w358612] at d
  refine ⟨⟨fun x u => ⟨w844588.2 ⟨k ⟨∅, empty_subset _, by simp⟩ u, fun y v z => ?_⟩, ⟨_, x, rfl, v048702 (one_mem _) x⟩, fun Y Z y z h =>
    (h ⟨x, rfl, w056879 x⟩).imp (k y) (k z)⟩, hl, w862949.1, d, w862949.2⟩, op, w570428 _ _ _ _ w087246 w862949 op⟩
  obtain ⟨F, f1, f2, w207706⟩ := (w603763 _ D μ₀ p Γ a).2 y v {x} (singleton_subset_iff.2 u) (finite_singleton x) z
  exact ⟨F, f1, f2, fun t m => (k ⟨{F}, singleton_subset_iff.2 f1, rfl⟩ ⟨u, fun _ e => e ▸ w207706 x rfl⟩ m).2 F rfl⟩

end
open Matrix w581521 Set w228282.v542856
open w892357 hiding up
open w810138.F (w357546)
theorem w318654 (A : w481439) (lv : F.w249175) (pd : w234091.v499387) : w786934 := by
  rintro w749342 l1 w579066 emb w377185 aut w603763 grp w131841 w095070 ta w627172 w962462 w344057 mod alg ⟨S, zp⟩ n D μ₀ Γ p a a₁ ha
  obtain ⟨n1, w570428, w705934, w595371, tr, mu⟩ : w810138.F.w966260 ∧ w810138.F.v461021 ∧ w810138.F.w537396 ∧ w810138.F.w738794 ∧ w228282.w925875 ∧ w228282.w559053 :=
    ⟨A.G.f.w398042, A.G.f.w146935, A.G.f.w816270, A.G.f.w602140, A.k.w705197, A.b.w866508⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := w499190 (w499190 (w499190 (w579066 g) (grp n D μ₀ p g r B 𝔲 e)) (w499190 (w131841 g) (w095070 g)))
    (w499190 (w499190 (mod g) (w499190 (alg g) (zp g))) (mu g))
  have w894543 := dvd_mul_right 3 M
  obtain ⟨⟨⟨w579066, Γ₀, gp⟩, w131841, w095070⟩, ⟨mod, alg, zp⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.w419095.1
  have bs := ((S.C B.D).base _ (mul_pos three_pos M0) w894543).1
  have gen := (w579066 r 𝔲 𝒟 w894543 B _ _ _ bs).2
  replace w131841 := w131841 r 𝔲 𝒟 w894543 B _ _ _ bs n D μ₀ e Γ₀ p gp
  replace w095070 := w095070 r 𝔲 𝒟 w894543 B _ _ _ bs n D μ₀ e Γ₀ p gp
  obtain ⟨⟨𝒯, w457948⟩, par⟩ := mod r 𝔲 𝒟 w894543 B _ _ _ bs
  replace alg := alg r 𝔲 𝒟 w894543 B _ _ _ bs
  replace zp := zp r 𝔲 𝒟 w894543 B
  beta_reduce at w131841 w095070 alg zp
  generalize w228768 𝒟.θ ((S.C B.D).θ (3 * M)) = θ at gen w131841 w095070 w457948 par alg zp
  clear w579066 mod mu bs h
  obtain ⟨l1, w079641⟩ := l1 g r B
  replace l1 := l1 𝔲 e.w419095.1
  obtain ⟨d1, d2, d3, -⟩ := w377185 n D μ₀ p g r B 𝔲 e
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
  obtain ⟨E₂, e₂, pr⟩ := pd B.E B.E
  obtain ⟨w415444, zp⟩ := zp _ (m a₁ ha)
  have uo : ∀ W ⊆ v202846 D μ₀, w810138.F.v556251 (B.X r) (w357546 θ) (w059429 (3 * M) (e.σ '' W)) → up (B.X r) θ e.σ W = w059429 (3 * M) (e.σ '' W) := fun W s c =>
    Subset.antisymm (ul s c fun x t => w884074 ⟨x, t, rfl⟩) fun T t => by
      obtain ⟨γ, b, δ, b', _, ⟨x, y, rfl⟩, q⟩ := id t
      exact ⟨w042137 c t, x, y, (par _ (m x (s y)) _ (w042137 c t)).2 ⟨γ, b, δ, b', _, ((w079641 _ _).2 (l1 _ (m x (s y))).2.1).1, q⟩⟩
  have sU : ∀ U, w253276 D U → (v892529 D μ₀ a₁ U).Nonempty → w879484 (3 * M) 𝔲 (e.σ a₁) (up (B.X r) θ e.σ (v892529 D μ₀ a₁ U)) := fun U u v => by
    obtain ⟨𝔥, G, w456038, w475049⟩ := (w627172 n D μ₀ p g r B 𝔲 e a₁ ha E₂ e₂ pr).1 U u v
    have : w879484 (3 * M) 𝔲 (e.σ a₁) (w059429 (3 * M) (e.σ '' v892529 D μ₀ a₁ U)) :=
      ⟨E₂, e₂, 𝔥, G, pr, (v.image _).mono fun _ => w884074, w456038, by rw [w475049]⟩
    rwa [uo _ (fun _ x => x.1) (w415444.1 _ this).1]
  have w807418 : ∀ Z, w879484 (3 * M) 𝔲 (e.σ a₁) Z → ∀ x ∈ v202846 D μ₀, e.σ x ∈ Z → ∃ U, w253276 D U ∧ x ∈ v892529 D μ₀ a₁ U ∧ ∀ y ∈ v892529 D μ₀ a₁ U, e.σ y ∈ Z := by
    intro Z s x u v
    have c := w042137 (w415444.1 _ s).1
    obtain ⟨E', e', 𝔥, G, w634831, -, k, rfl⟩ := s
    obtain ⟨γ, b, δ, b', z, t, q⟩ := v
    have i := w228282.w822929 A.l b
    have i' := w228282.w208700 A.l i
    obtain ⟨w643958, G', k', w⟩ := ta g r B 𝔲 E' e' 𝔥 G γ δ (w912113 lv _ w894543 b') w634831 i k
    have x' : v033979 B B e' w643958 G' (e.σ a₁) (e.σ x) := q ▸ (w _ z (c (w884074 t))).1 t
    obtain ⟨U, u', f⟩ := (w627172 n D μ₀ p g r B 𝔲 e a₁ ha E' e' w634831).2 w643958 G' k' x u x'
    refine ⟨U, u', f.ge ⟨u, x'⟩, fun y h => ?_⟩
    obtain ⟨_, -, -, mm, -⟩ := (w749342 g r B).1 _ i' _ (w912113 lv _ w894543 (inv_mem b'))
    have w601501 : v481252 γ δ (v481252 γ⁻¹ δ⁻¹ (e.σ y)) = e.σ y := by simpa using w764554 A i' δ⁻¹ (m y h.1)
    exact ⟨γ, b, δ, b', _, (w _ _ (mm _ (m y h.1)).1).2 (w601501.symm ▸ (f.le h).2), w601501.symm⟩
  have w504903 : v232593 D μ₀ ⊤ = v202846 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => w581521.L.w395428.2 fun _ => trivial
  have w150603 : v892529 D μ₀ a₁ ⊤ = v202846 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => w643198.2 fun _ => trivial
  have w605006 : w253276 D ⊤ := ⟨fun _ _ _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩⟩
  have m0 : μ₀ ∈ v232593 D μ₀ ⊤ := w504903.ge (mem_connectedComponentIn p)
  have sY := w150603 ▸ sU ⊤ w605006 ⟨_, w150603.ge ha⟩
  have w573453 := fun Λ Z b h => w962462 _ D μ₀ p Λ Z b ((w344057 _ D μ₀ p Λ a₁ ha).1 Z h)
  have w916319 := fun {W} c => w594651 (w415444.1 _ sY).1 (w095070 W c)
  have mu := fun {W} c {x} => w744000 m (w095070 W c) (p := x)
  have w141970 : ∀ W, w810138.F.v556251 (v202846 D μ₀) (w382262 D μ₀ Γ₀) W → {x ∈ v202846 D μ₀ | e.σ x ∈ up (B.X r) θ e.σ W} = W := fun W c =>
    Set.ext fun x => ⟨fun h => (mu c h.1).1 h.2, fun h => ⟨w042137 c h, (mu c (w042137 c h)).2 h⟩⟩
  have := w221819 (n := n)
  obtain ⟨w087246, -, w358612, w862949⟩ := tr _ _ _ (w382262 D μ₀ Γ₀) (w924124 D μ₀ Γ₀ a₁) _ _ _ (up (B.X r) θ e.σ) no w415444
    ⟨⊤, w605006.1, w605006.2, ⟨_, ha⟩, ((congrArg _ w150603).trans (hl _ (w766565 _))).symm⟩
    (fun W W₁ => by ext T; simp only [w228282.v542856.up, mem_union, mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [w228282.v542856.up]) ⟨fun W c => ⟨w916319 c, w204465 (w042137 c)⟩, fun W c W₁ c₁ e => by rw [← w141970 W c, e, w141970 W₁ c₁],
      fun W' c => ⟨_, cl _ (v105279 m c.1), v467137 m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := cl _ (v105279 m (no.union _ _ (w916319 c) (w916319 c₁)))
      simp only [mem_union, and_or_left, ofPred_or] at this
      rwa [w141970 W c, w141970 W₁ c₁] at this)
    (by simpa using cl _ (v105279 m no.empty)) fun Z => ⟨fun h => ⟨(w573453 Γ₀ Z gp.1 h).1, by
      have c := w042137 (w573453 Γ₀ Z gp.1 h).1
      obtain ⟨U, u, u', t, rfl⟩ := h
      obtain ⟨_, t, t', -⟩ := t
      have s := sU U ⟨u, u'⟩ ⟨t, t'⟩
      rwa [Subset.antisymm (ul c (w415444.1 _ s).1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (w855738 _ q.1.1 _ (c v)).2 q.2⟩)
        (w204465 fun x v => ⟨x, v, w056879 x⟩)]⟩, fun ⟨c, s⟩ => by
      obtain ⟨_, ⟨U, ⟨u, t, l⟩, rfl⟩, q⟩ := gen _ ((fun U => up (B.X r) θ e.σ (v892529 D μ₀ a₁ U)) ''
        {U | w253276 D U ∧ (v892529 D μ₀ a₁ U).Nonempty ∧ v892529 D μ₀ a₁ U ⊆ Z}) (w415444.1 _ s) ((to_countable _).image _)
        (forall_mem_image.2 fun U u => (w415444.1 _ (sU U u.1 u.2.1)).1) fun T ⟨t, x, v, q⟩ => by
          obtain ⟨U, u, i, k⟩ := w807418 _ s x (w042137 c v) ((mu c (w042137 c v)).2 v)
          exact ⟨_, ⟨U, ⟨u, ⟨x, i⟩, fun y z => (mu c z.1).1 (k y z)⟩, rfl⟩, t, x, i, q⟩
      exact ⟨U, u.1, u.2, t.mono l, Subset.antisymm (fun x v => (q ((mu c (w042137 c v)).2 v)).2.imp fun y z =>
        ⟨z.1, (w855738 _ z.1.1 _ (w042137 c v)).1 z.2⟩) fun x ⟨y, z, w⟩ => (hl _ c).le ⟨y, l z, w⟩⟩⟩
  refine w861866 aut w603763 p n1 w570428 w705934 w573453 gp.1 a w087246 (fun V v 𝒵 w617143 w020316 u => ?_) (w862949 fun V v _ => zp V v) ?_
  · obtain ⟨_, ⟨Z, z, rfl⟩, q⟩ := gen _ (up (B.X r) θ e.σ '' 𝒵) ⟨w916319 v.1, v.2.1.elim fun x t => ⟨_, (mu v.1 (w042137 v.1 t)).2 t⟩,
      fun Y Y' y y' s => (v.2.2 _ _ (cl _ (v105279 m y)) (cl _ (v105279 m y')) fun x t => (s ((mu v.1 (w042137 v.1 t)).2 t)).imp
        (And.intro (w042137 v.1 t)) (And.intro (w042137 v.1 t))).imp (fun h => ul (w042137 v.1) y fun x t => (h t).2)
        fun h => ul (w042137 v.1) y' fun x t => (h t).2⟩ (w617143.image _) (forall_mem_image.2 fun Z z => w916319 (w020316 Z z))
      fun T ⟨t, x, w, q⟩ => let ⟨Z, z, i⟩ := u w; ⟨_, ⟨Z, z, rfl⟩, t, x, i, q⟩
    exact ⟨Z, z, fun x t => (mu (w020316 Z z) (w042137 v.1 t)).1 (q ((mu v.1 (w042137 v.1 t)).2 t))⟩
  · obtain ⟨w456038, w475049, w303567⟩ := d3 ⊤ (fun _ _ _ _ => trivial) _ m0
    have := alg _ _ ((w079641 _ _).1 w456038).1 (w475049 le_top)
    rw [w303567, w504903] at this
    rw [← uo _ subset_rfl this.1.1, d1, d2] at this
    rw [w358612, ← this.2, Nat.add_sub_cancel]
    exact ((n1 _ _ _ no).2.2.2.2 _ this.1).1

end w175273.v568754

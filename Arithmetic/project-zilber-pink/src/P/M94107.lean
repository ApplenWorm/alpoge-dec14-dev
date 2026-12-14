import P.M92353

set_option autoImplicit false
noncomputable section
namespace w581521.w882884
open MvPowerSeries IsLocalRing w581521.w397618 w581521.v169275 w581521.v169275.P w581521.w243304
open w581521.w397618.w534253 hiding X ext
open w572068 (w962288 w710034)
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {p j N : ℕ} {e f : T.R} {w w' : ValuationSubring T.Ω} {A H : Subgroup T.G}
  {g β γ : T.G} {s s' : ℂˣ} {Φ Φ' : w509195 T} {x y : T.X} {I : w529675 m} {τ : w213904 T} {𝓗 : Set T.G}

theorem w923465 (G : w161820 m V p) (b : w931005 m V p s g Φ x I τ) (W : w654877 m V τ w) : w239205 m V p Φ w :=
  ⟨W.1, fun i => (W.2 _ (b.fr i).1).1, ⟨I 0, w169686 W (b.fr _).1 (by rw [b.w219048.1.2.2.1, b.pb.1, b.pb.2]; exact v138830 G b.w219048.1)⟩,
    fun i l => (W.2 _ (w974869 ((b.fr i).2 l))).2.2 ((b.fr i).2 l)⟩
theorem w225675 (w779923 : w681509) (G : w161820 m V p) (u : m.v878938 V w) (β : T.G) : ∃ s Φ, w497977 s β Φ ∧ (∀ i, T.ι (Φ (m.z i)) ∈ w) ∧
    ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1 := by
  obtain ⟨i, z⟩ := w539680 G u
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨l, w702372, l1⟩ := v563462 w (fun i => T.ι (T.ρ β⁻¹ (m.z i))) ⟨i, by simpa using (w626910.1 z).1⟩
  obtain ⟨c, e⟩ := G.val u (T.ι (T.ρ β⁻¹ (m.z l)))⁻¹
  have c0 : (c : ℂ) ≠ 0 := fun t => w702372 (by simpa [show c = 0 from Subtype.ext t] using e)
  obtain ⟨Φ, b⟩ := (w779923 T).2.2 (.mk0 _ c0) β c.2
  have k : ∀ i, w.valuation (T.ι (Φ (m.z i))) = w.valuation (T.ι (T.ρ β⁻¹ (m.z i)) / T.ι (T.ρ β⁻¹ (m.z l))) := fun i => by
    rw [show Φ (m.z i) = T.ρ β⁻¹ (m.z i) * algebraMap w340002 T.R c from w652441 fun x => by
      rw [b, w558391.w395293, map_mul, w001073, inv_inv, AlgHom.commutes, mul_comm]; rfl, map_mul, map_mul, ← e, ← map_mul, div_eq_mul_inv]
  exact ⟨_, Φ, b, fun i => (w.valuation_le_one_iff _).1 (k i ▸ w389279 (l1 i)), l, by rw [k, div_self w702372, map_one]⟩
theorem v302180 (B : w962288 m.Γ 𝓗 N) : ∃ R : Finset T.G, ∀ β ∈ 𝓗, ∃ r ∈ R, r * β⁻¹ ∈ m.Γ := by
  obtain ⟨-, S, -, k⟩ := B
  have := fun t => w649621 (m := m) le_rfl (w170906 m.op.1 t)
  refine ⟨(S.finite_toSet.biUnion fun t _ => Set.finite_range fun q : w153377 m.Γ (w391106 t m.Γ) => t * (q.out : T.G)⁻¹).toFinset, fun β b => ?_⟩
  obtain ⟨t, t1, t2⟩ := k β b
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul ((w391106 t m.Γ).subgroupOf m.Γ) ⟨_, inv_mem t2⟩
  refine ⟨_, (Set.Finite.mem_toFinset _).2 (Set.mem_biUnion t1 ⟨(⟨_, inv_mem t2⟩ : m.Γ), rfl⟩), ?_⟩
  beta_reduce
  rw [e]
  simpa [mul_assoc] using inv_mem (show t * a.1.1 * t⁻¹ ∈ m.Γ from a.2)
theorem w692212 {y' : T.X} (h : w710034 m V p y y') (a : γ ∈ m.Γ) (b : β ∈ m.Γ) : w710034 m V p (γ • y) (β • y') :=
  ⟨h.1.smul a, h.2.imp fun _ k i => by rw [w060802 (m.w053239 i) a, w060802 (m.w053239 i) b]; exact k i⟩

theorem v463399 (w779923 : w681509) (w733006 : w211167) (ge : w802107) (w842588 : w256031) : w803620 := by
  classical
  intro T m V p G 𝓗 δ s Φ x I τ B a b
  obtain ⟨w, W, -⟩ := w382719 w842588 G b.w219048.1
  have F := w923465 G b W
  replace b := b.pb.1
  have J := F.v955376 ge w842588 G b
  have D := F.v989340 G (w361913 B a).1 b J
  obtain ⟨e, S⟩ := D.v709014 W.1 (w058314 δ) inf_le_left
  obtain ⟨R, hR⟩ := v302180 B
  choose d f f1 f2 w207706 w816711 using fun r : T.G => show ∃ d, ∃ f ∈ m.B V ⊥, T.v593690 d f ∧ w.valuation (T.ι f) = 1 ∧ ∀ y,
      V.valuation (T.ev y f) = 1 → r ∈ 𝓗 → w710034 m V p y (r • y) → r * δ⁻¹ ∈ m.Γ by
    obtain ⟨s', Φ', b', o, u⟩ := w225675 w779923 G W.1 r
    by_cases n : ∀ i l : m.κ, w.valuation (T.ι (v694194 p Φ' i l)) < 1
    · refine ⟨0, 1, one_mem _, by simpa using w185959 1, by simp, fun _ _ k _ => ?_⟩
      obtain ⟨γ, l, q, y⟩ := v584265 G B a k b b' J (w239205.v955376 ge w842588 G b' ⟨W.1, o, u, n⟩)
      simpa [mul_assoc] using mul_mem q (inv_mem (show δ * γ * δ⁻¹ ∈ m.Γ from
        (D γ l fun j f r d => y j f (m.w708764.1 r).1 d (w700898 W.1 r)).2))
    obtain ⟨i, l, n⟩ : ∃ i l : m.κ, ¬ w.valuation (T.ι (v694194 p Φ' i l)) < 1 := by simpa only [not_forall] using n
    choose k t t1 t2 w823203 w748634 using fun i => w132496 G bot_le W.1 w308078 (o i) ((w765984 b').2 (m.w617143 i))
    have q : ∀ i, (∏ i, t i) * Φ' (m.z i) ∈ m.B V ⊥ := fun i => by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]; exact mul_mem (prod_mem fun i _ => t1 i) (w748634 i)
    have z := fun i => pow_mem (m.w152723 (V := V) bot_le (m.w643224 V i)) p
    have v : (∏ i, t i) * v694194 p Φ' i l ∈ m.B V ⊥ := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc]; exact sub_mem (mul_mem (q i) (z l)) (mul_mem (q l) (z i))
    exact ⟨_, _, v, w288762 (w818543 _ fun i _ => t2 i) (w876948 b' i l).1, v482476 (w700898 W.1 v) (by rwa [map_mul, w747653 (by simp [w823203])]),
      fun y u _ h => ((w149914 G.1.ne_zero b' h (fun i => w558391.w263381 h.1.1 (q i)) i l).ne u).elim⟩
  obtain ⟨N, w240417⟩ := S.w044465 G w733006 b F
  obtain ⟨i, u⟩ := F.one
  obtain ⟨j, w626790⟩ := S.dg
  have P := prod_mem (t := R) fun r _ => f1 r
  obtain ⟨h, h1, h2, h3, h4⟩ := v105279 le_rfl (mul_mem (mul_mem (w858269 S.mem) (w240417 i)) P) T.ι (fun _ => w700898 W.1) (by simp [S.one, u, w207706])
  obtain ⟨k, h3⟩ := h3 _ (w288762 (w288762 w626790 (w288762 (w524589 w626790 N) ((w765984 b).2 (m.w617143 i)))) (w818543 R fun r _ => f2 r))
  refine ⟨k, ⟨h, w418024 G (w858269 h1) (m.w708764.1 h1).1⟩, h3, fun t => ((W.1 _).2.2 t).ne h2, fun y o v => ?_⟩
  obtain ⟨γ, l, v⟩ : ∃ γ ∈ m.Γ, V.valuation (T.ev (γ • y) (e * (e ^ N * Φ (m.z i)) * ∏ r ∈ R, f r)) = 1 := by_contra fun n =>
    (show V.valuation _ < 1 from h4 (w050227 (T.ev y : T.R →+* ℂ) V) fun γ l t r => show V.valuation (T.ev y _) < 1 by
      rw [map_mul, w001073]
      exact small (w891295 (w558391.w263381 (o.smul (inv_mem l)).1 (mul_mem (mul_mem (w858269 S.mem) (w240417 i)) P)) fun z => n ⟨_, inv_mem l, z⟩)
        (w558391.w263381 o.1 r)).ne v
  replace o := o.smul l
  have t := fun f (r : f ∈ m.B V ⊥) => w558391.w263381 o.1 r
  rw [map_mul (T.ev _), map_mul (T.ev _)] at v
  obtain ⟨v1, v3⟩ := w262505 (mul_mem (t _ (w858269 S.mem)) (t _ (w240417 i))) (t _ P) v
  obtain ⟨v1, v2⟩ := w262505 (t _ (w858269 S.mem)) (t _ (w240417 i)) v1
  refine ⟨γ, l, ?_, fun β k w223984 => ?_⟩
  · obtain ⟨I', τ', c⟩ := (w842588 T m V p G _).1 o
    replace v2 : V.valuation (T.ev (γ • y) (Φ (m.z i))) = 1 := by simpa [v1] using v2
    have := w692212 (y' := δ • γ • y) ⟨o, s * T.ev (γ • y) (m.z i) ^ p / T.ev (γ • y) (Φ (m.z i)), fun n => by
      have := (w626910.1 v2).1
      rw [← w747653 v2]
      convert (S.w583643 G w733006 w842588 c v1 (w876948 b n i).2 (w424625 (F.fr n i))).2 (F.fr n i) 0 using 2
      rw [coeff_zero_eq_constantCoeff, c.2.2.1, map_sub, map_mul, map_mul, map_pow, map_pow, b _ (m.z n), w558391.w395293]
      field_simp⟩ (inv_mem l) (one_mem _)
    simpa [mul_smul] using this
  have k := (B.1 β k _ (inv_mem l)).2
  obtain ⟨r, r1, r2⟩ := hR _ k
  rw [← Finset.mul_prod_erase R f r1, map_mul (T.ev _)] at v3
  have := w816711 r _ (w262505 (t _ (f1 r)) (t _ (prod_mem fun r _ => f1 r)) v3).1 (by simpa [mul_assoc] using (B.1 _ k _ r2).1)
    (by simpa [mul_smul] using w692212 w223984 l r2)
  simpa [mul_assoc] using mul_mem (inv_mem r2) this

theorem w392787 (b : w497977 s g Φ) (b' : w497977 s' g Φ') (i l : m.κ) : Φ (m.z i) * Φ' (m.z l) = Φ (m.z l) * Φ' (m.z i) := w652441 fun x => by
  simp only [map_mul, b _ _, b' _ _, w558391.w395293]; ring
theorem w358394 (G : w161820 m V p) (l : m.v080436 A) (le : H ≤ m.Γ) (u : m.v878938 V w) (u' : m.v878938 V w')
    (h : ∀ f ∈ m.B V H, w'.valuation (T.ι f) < 1 → w.valuation (T.ι f) < 1) : ∃ γ ∈ H, ∀ f ∈ T.v062926 A,
      (w.valuation (T.ι f) < 1 → w'.valuation (T.ι (T.ρ γ⁻¹ f)) < 1) ∧ (w.valuation (T.ι f) = 1 → w'.valuation (T.ι (T.ρ γ⁻¹ f)) = 1) := by
  classical
  have := w649621 le l.op
  have := Fintype.ofFinite (w153377 H A)
  choose P w047994 w260135 using fun q : w153377 H A => v974137.T.v903378 ((T.ι.comp (T.ρ q.out : T.R →+* T.R)).comp (m.B V A).subtype) w
    fun b => w700898 u (w697864 (le q.out.2) b.2)
  obtain ⟨Q, -, w565278⟩ := v974137.T.v903378 (T.ι.comp (m.B V A).subtype) w' fun b => w700898 u' b.2
  obtain ⟨q, -, k⟩ := (Ideal.subset_union_prime_finite (Set.finite_univ (α := w153377 H A)) (f := P) (1 : H) (1 : H) (fun i _ _ _ => w047994 i)
      (I := Q)).1 fun b r => by_contra fun n => by
    have a := (m.w708764.1 b.2).1
    have t := fun q : w153377 H A => w697864 (le q.out.2) b.2
    refine (h (∏ q : w153377 H A, T.ρ q.out b.1) (m.w708764.2 ⟨by simpa [Polynomial.coeff_zero_prod] using w184731 a 0,
      w994386.1 (prod_mem fun q _ => t q)⟩) ?_).ne ?_
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ((1 : H) : w153377 H A)), w701782 a, map_mul]
      exact small ((w565278 b).1 r) (w700898 u' (prod_mem fun q _ => t q))
    · rw [map_prod, map_prod]
      exact Finset.prod_eq_one fun q _ => v482476 (w700898 u (t q)) fun z => n (Set.mem_biUnion trivial ((w260135 q b).2 z))
  have a := inv_mem (le q.out.2)
  have w456038 : ∀ f ∈ m.B V A, w.valuation (T.ι f) = 1 → w'.valuation (T.ι (T.ρ (q.out : T.G)⁻¹ f)) = 1 := fun f b t => v482476 (w700898 u' (w697864 a b))
    fun z => ((w260135 q _).1 (k ((w565278 ⟨_, l.w006465 V a b⟩).2 z))).ne ((congrArg (fun y => w.valuation (T.ι y)) (v074746 _ f)).trans t)
  refine ⟨q.out, q.out.2, fun f b => ⟨fun t => ?_, fun t => ?_⟩⟩
  · obtain ⟨c, c1, c2, w915672⟩ := w214090 G u t
    obtain ⟨e, e1, e2, w694113⟩ := w029969 G l.le u ((w409063 A).mul_mem ((w409063 A).algebraMap_mem _) b) c2
    rw [w915672, map_mul, map_mul, AlgEquiv.commutes]
    exact small ((u'.w246155 c).2 c1) (w591423 (w456038 e e1 e2) (by rw [← map_mul, ← map_mul]; exact w700898 u' (w697864 a w694113)))
  · obtain ⟨e, e1, e2, w694113⟩ := w029969 G l.le u b (w097851 t)
    rw [← w747653 (w456038 e e1 e2), ← map_mul T.ι, ← map_mul]; exact w456038 _ w694113 (by simp [e2, t])

theorem w966871 (w779923 : w681509) (ge : w802107) (w842588 : w256031) (w368920 : w158891) (cn : w556136) : w006957 := by
  rintro T m V p G 𝓗 δ s Φ x I τ s' Φ' y I' τ' B a w059037 b' c ⟨u, -, -, -, h⟩ σ Ψ A w733864 w986635 lv eA
  obtain ⟨w, W, -⟩ := w382719 w842588 G w059037.w219048.1
  obtain ⟨w', W', k⟩ := w382719 w842588 G c
  have F := w923465 G w059037 W
  have b := w059037.pb.1
  have t := c.2.2.1
  have z := v138830 G c
  set i := I' 0
  have zp := fun l => (w589893 (w943403 G) ((w842588 T m V p G y).2 I' τ' c (w470140 m V l)).1).1
  have n : τ' (Φ (m.z i)) * (τ' (Φ (m.z i)))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ fun e => (h i 0).ne (by
    rw [t, b, w558391.w395293, mul_eq_zero_iff_left s.ne_zero] at e
    simp [t, b' _ _, w558391.w395293, e, z])
  obtain ⟨u, h⟩ : ∃ u, ∀ l, w943200 V (u * τ' (Φ (m.z l)) - τ' (m.z l) ^ p) := ⟨u * τ' (Φ' (m.z i)) * (τ' (Φ (m.z i)))⁻¹, fun l => by
    have := congrArg τ' (w392787 b b' i l)
    simp only [map_mul] at this
    convert h l using 2
    linear_combination u * τ' (Φ' (m.z l)) * n - u * (τ' (Φ (m.z i)))⁻¹ * this⟩
  have h1 : ∀ l, w387077 V (u * τ' (Φ (m.z l))) := fun l => sub_add_cancel (u * _) _ ▸ fun a => add_mem (w974869 (h l) a) (zp l a)
  have h0 : ∀ l, V.valuation (constantCoeff u * T.ev y (Φ (m.z l)) - T.ev y (m.z l) ^ p) < 1 := fun l => by simpa [t] using h l 0
  have h2 : V.valuation (constantCoeff u * T.ev y (Φ (m.z i))) = 1 := w305471 (by simp [z]) (h0 i)
  have i0 : T.ι (Φ (m.z i)) ≠ 0 := fun e => by simp [show Φ (m.z i) = 0 from w644635 (e.trans (map_zero _).symm)] at h2
  obtain ⟨s₁, Φ₁, b₁, o, v⟩ := w225675 w779923 G W'.1 δ
  have F₁ : w239205 m V p Φ₁ w' := ⟨W'.1, o, v, fun l n => by
    have : w943200 V (u * τ' (v694194 p Φ l n)) := by
      convert w802456 (w047662 (h l) (zp n)) (w047662 (h n) (zp l)) using 1
      simp only [map_sub, map_mul, map_pow, w470140]; ring
    convert w582571 (o i) ((k _ _ u (w974869 this) (h1 i) (w470235 (by simpa [t] using h2))).2 this) using 2
    rw [← mul_div_assoc, eq_div_iff i0, ← map_mul, ← map_mul]
    exact congrArg _ (by linear_combination m.z n ^ p * w392787 b b₁ i l - m.z l ^ p * w392787 b b₁ i n)⟩
  obtain ⟨N, le, l⟩ := m.w502688 ((T.up A lv.1).2.1 _ (w170906 lv.1 δ))
  obtain ⟨γ, g1, g2⟩ := w358394 G l (H := m.Γ ⊓ w391106 δ m.Γ) inf_le_left W.1 W'.1 fun f r q => w503012 T.ι fun j => v224196 G (w361913 B a).1 b b₁
    (F.v955376 ge w842588 G b) (F₁.v955376 ge w842588 G b₁) (m.w708764.1 (w558391.w064678 r j)).1 (w279595 f j) (w700898 W.1 (w558391.w064678 r j)) (grw W'.1 r q j)
  obtain ⟨w206821, w909882⟩ := cn T m V p G 1 s δ Φ x I τ σ Ψ A (by rwa [pow_one]) (by rwa [pow_one]) w986635 lv eA
  replace w368920 := (w368920 T m V p G A lv.1 lv.2.1 eA).1
  have c₁ := w506150 G c g1.1
  have φ : ∀ l, T.ρ γ⁻¹ (Φ (m.z l)) = Φ (m.z l) := fun l => w995280 b (m.w053239 l) _ (inv_mem g1)
  let r : ℂˣ := .mk0 _ (left_ne_zero_of_mul (w626910.1 h2).1)
  have e : ∀ l, T.ev (r • s • δ • γ • y) (m.z l) = constantCoeff u * T.ev y (Φ (m.z l)) := fun l => by
    rw [w558391.w395293, ← b, w060802 (w995280 b (m.w053239 l)) g1]; rfl
  have pt : ∀ y', (∀ l, V.valuation (T.ev y' (m.z l) - T.ev y (m.z l) ^ p) < 1) → m.w300491 V y' := fun y' q => w558391.w074953.2
    ⟨fun l => sub_add_cancel (T.ev y' _) _ ▸ add_mem (w424625 (q l)) (pow_mem (c.1.1 l) p),
      (w558391.w074953.1 c.1).2.imp fun _ d => ⟨d.1, fun l v => w305471 (by simp [d.2 l v]) (q l)⟩⟩
  have o := pt _ fun l => (e l).symm ▸ h0 l
  obtain ⟨I₂, τ₂, c₂⟩ := (w842588 T m V p G _).1 o
  refine ⟨γ, g1, fun y' mv q => ⟨r * s, ?_⟩⟩
  rw [mul_smul]
  refine ⟨o, pt _ fun l => ?_, fun f d => ?_⟩
  · have := q _ (m.w152723 lv.2.1 (m.w643224 V l))
    rwa [← mv _ (w154429 lv.2.1 (m.w053239 l)), w986635.2.1, w060802 (m.w053239 l) g1.1] at this
  obtain ⟨f, rfl⟩ := Ψ.surjective f
  rw [w415757 f, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
  have d : co f j ∈ m.B V A := w558391.w064678 ((w206821 f).1 d) j
  have w732350 : T.v593690 j (co f j) := w279595 f j
  generalize co f j = f at d w732350 ⊢
  have d' := (w206821 f).2 d
  have w936136 := w986635.1.2.1 j f w732350
  have w733844 := fun l => w154429 (le.trans (inf_le_inf lv.2.1 (Subgroup.comap_mono lv.2.1))) (w995280 (H := m.Γ) b (m.w053239 l))
  have D := (w909882 j f d w732350).2 i
  rw [pow_one] at D
  have D := (g2 _ ((w409063 N).sub_mem ((w409063 N).mul_mem ((w409063 N).pow_mem (w154429 l.le (m.w053239 i)) _) (w154429 le (w995280 b (m.w708764.1 d').1)))
    ((w409063 N).mul_mem ((w409063 N).pow_mem (w733844 i) j) ((w409063 N).pow_mem (w154429 (le.trans inf_le_left) (m.w708764.1 d).1) p)))).1
    ((W.2 _ (w974869 D)).2.2 D)
  have U := (g2 _ (w733844 i)).2 (F.w986091 (W.1.v791575 (a := w470140 m V i) fun v => (w558391.w992355 c.1.1 v).ne z))
  rw [φ] at U
  have w857491 := fun {F : v071449 T ℂ} (h : w387077 V F) n => w647310.2 (pow_mem (w647310.1 h) n)
  have := (k (T.ρ γ⁻¹ (m.z i ^ (p * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ p)) (Φ (m.z i) ^ j) (u ^ j) (by
    convert w080399 (w054207 (w857491 (zp i) j) ((w560715 G b c₁.2.2.1 (t := r) (μ := u) rfl c₂ w936136 (w368920 _ _ _ c₂ _ d')).1 fun l => by
      simpa [φ, mul_comm, -map_inv] using h1 l)) (w054207 (w857491 (h1 i) j) (w857491 (w368920 _ _ _ c₁ f d) p)) using 1
    simp only [map_sub, map_mul, map_pow, w470140, φ, m.w053239 i _ (inv_mem g1.1), show ∀ a, τ'.comp (T.ρ γ⁻¹) a = τ' (T.ρ γ⁻¹ a) from fun _ => rfl]; ring)
    (by simpa [mul_pow] using w857491 (h1 i) j) (w470235 (by rw [map_pow, ← mul_pow, map_pow, map_pow, map_mul, t, h2, one_pow]))).1
    (by rw [map_div₀, map_pow, map_pow, U, one_pow, div_one]; exact D) 0
  obtain ⟨ν, hν⟩ := sub_dvd_pow_sub_pow (⟨_, w097851 h2⟩ : V) (⟨_, c.1.1 i⟩ ^ p) j
  have z : V.valuation (T.ev y (m.z i) ^ (p * j)) = 1 := by simp [z]
  rw [mv f (m.w708764.1 d).1, ← w747653 z]
  convert V.valuation.map_sub_lt (V.valuation.map_add_lt this (small (small (h0 i) ν.2) (pow_mem (w558391.w263381 c₁.1.1 d) p)))
    (w582571 (w097851 z) (q f d)) using 2
  replace hν := congrArg Subtype.val hν
  simp only [coeff_zero_eq_constantCoeff, map_sub, map_mul, map_pow, t, φ, m.w053239 i _ (inv_mem g1.1), w001073, inv_inv, b _ (Ψ f),
    show T.ev (r • _) _ = _ from w936136 r _, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, SubmonoidClass.coe_pow, r, Units.val_mk0] at hν ⊢
  linear_combination T.ev (γ • y) f ^ p * hν

end w581521.w882884

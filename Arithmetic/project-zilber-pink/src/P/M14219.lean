import P.M84396
import P.M55269
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w175273.w915989
open MvPolynomial Filter w228282
open Matrix hiding vec
open w810138 (w478944 w300491 ex)
open w810138.F (w340002)

section
variable {κ κ' ι ι' : Type} {K : Subfield ℂ} {x : κ → ℂ} {x' : κ' → ℂ} {y : ι → ℂ}
theorem w644550 (n' : x' ≠ 0) : w397363 K x ≤ w397363 K (w482155 x x') := by
  obtain ⟨o, h⟩ := Function.ne_iff.1 n'
  refine sup_le le_sup_left (Subfield.closure_le.2 ?_)
  rintro _ ⟨c₀, c, rfl⟩
  have := w589352 K (w482155 x x') (c₀, o) (c, o)
  rwa [w143258, div_self h, mul_one] at this
theorem w109382 (n : x ≠ 0) (n' : x' ≠ 0) (h : ∀ c₀ c, y c / y c₀ ∈ w397363 K x) (c₀ c) :
    w482155 y x' c / w482155 y x' c₀ ∈ w397363 K (w482155 x x') := by
  obtain ⟨o, ho⟩ := Function.ne_iff.1 n
  have := w589352 K (w482155 x x') (o, c₀.2) (o, c.2)
  rw [w143258, div_self ho, one_mul] at this
  rw [w143258]
  exact mul_mem (w644550 n' (h _ _)) this
theorem w910465 (R : w771037) [Fintype κ] [Fintype ι] [IsAlgClosed K] {n : ℕ} {t : Fin n → ℂ} (w456038 : AlgebraicIndependent ℚ t)
    (w824431 : ∀ j, t j ∈ K) (w353047 : ∀ s ∈ K, IsAlgebraic (Subfield.closure (Set.range t)) s) (x0 : x ≠ 0) (w253539 : y ≠ 0)
    (h1 : ∀ j, t j ∈ w397363 w340002 x) (h2 : ∀ E c₀ c, y c / y c₀ ∈ w397363 E x)
    (h3 : ∀ E, (∀ j, t j ∈ E) → ∀ c₀ c, x c / x c₀ ∈ w397363 E y) : v857391 w340002 x = v857391 K y + n := by
  have t0 : (fun o : Option (Fin n) => o.elim 1 t) ≠ 0 := fun e => one_ne_zero (congrFun e none)
  have w258636 : ∀ E : Subfield ℂ, (∀ j, t j ∈ E) → ∀ o o' : Option (Fin n), (o.elim 1 t / o'.elim 1 t : ℂ) ∈ E :=
    fun E hE o o' => div_mem (by cases o; exacts [one_mem E, hE _]) (by cases o'; exacts [one_mem E, hE _])
  generalize hK₀ : w397363 w340002 (fun o : Option (Fin n) => o.elim 1 t) = K₀
  have w269957 : ∀ j, t j ∈ K₀ := fun j => by
    have := w589352 w340002 (fun o : Option (Fin n) => o.elim 1 t) none (some j)
    rw [hK₀] at this; simpa using this
  have w692547 : K₀ ≤ K := by
    rw [← hK₀]
    exact sup_le (w374978 K) (Subfield.closure_le.2 (by rintro _ ⟨o, o', rfl⟩; exact w258636 K w824431 _ _))
  have r1 := (R _ _ w340002 _ _ t0 x0).2.1
  have r2 := (R _ _ w340002 _ _ x0 t0).2.2.1.1 fun o o' => w119619 (w258636 _ h1 _ _)
  have w080042 := w604793 R x0 w253539 fun i i' => w119619 (h2 K₀ i i')
  have w773159 := w604793 R w253539 x0 fun i i' => w119619 (h3 K₀ w269957 i i')
  have w126696 := ((R _ _ K₀ _ _ w253539 w253539).2.2.2 K w692547).2 fun s hs =>
    w532189 (Subfield.closure_le.2 (Set.range_subset_iff.2 w269957)) (w353047 s hs)
  rw [w007641 R w456038, hK₀] at r1
  omega
theorem w094443 {α : ι → ι' →₀ ℕ} {N k : ℕ} (hN : ∀ i, (α i).degree = N) (π : ι' → κ) {t : ι' → ℂ} (ht : ∀ i, t i ∈ K)
    {𝒰 : Ultrafilter ℕ} {u : ℕ → κ → ℂ} {v : ℕ → κ' → ℂ} {c c'} (h : w978083 K 𝒰 (fun m => Sum.elim (fun i => u m i / u m c)
      fun i => v m i / v m c') (Sum.elim (fun i => x i / x c) fun i => x' i / x' c'))
    (ev : ∀ᶠ m in (𝒰 : Filter ℕ), u m c ≠ 0 ∧ v m c' ≠ 0) (h0 : x c ≠ 0) (w918091 : x' c' ≠ 0) {P : MvPolynomial (ι × κ') ℂ}
    (hP : P.IsHomogeneous k) (o : Over K P) : eval (w482155 (v454453 α fun i => x (π i) * t i) x') P = 0 ↔
      ∀ᶠ m in (𝒰 : Filter ℕ), eval (w482155 (v454453 α fun i => u m (π i) * t i) (v m)) P = 0 := by
  have e : ∀ (x : κ → ℂ) (y : κ' → ℂ), x c ≠ 0 → y c' ≠ 0 → (eval (w482155 (v454453 α fun i => x (π i) * t i) y) P = 0 ↔
      eval (w482155 (v454453 α fun i => x (π i) / x c * t i) fun i => y i / y c') P = 0) := fun x y a b =>
    w858241 (θ := id) (K := Set.univ) ⟨k, P, hP, fun _ => trivial, rfl⟩ (w926844 (w225183 hN ⟨x c, a, funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ a]⟩) (w772619 b))
  have := h.v011456 (fun i : ι × κ' => bind₁ (fun j => X (.inl (π j)) * C (t j)) (monomial (α i.1) 1) * X (.inr i.2))
    (fun i => (w890535 (v109832.2 ⟨monomial (α i.1) 1, by simp⟩) _ fun j => (w701656 K _).mul (w172925 (ht j))).mul
      (w701656 K _)) P o
  simp only [map_mul, w979088, eval_X, eval_C, ← w248699 α, Sum.elim_inl, Sum.elim_inr] at this
  exact (e x x' h0 w918091).trans (this.trans (eventually_congr (ev.mono fun m y => (e _ _ y.1 y.2).symm)))
end

theorem w906471 (a : w481439) {g r M n k : ℕ} {c 𝒯} (hg : w767388 g M c 𝒯) {𝔲 : w228282.Sub r} {w036708 : w228282.Sub (r + n)} (D : w228282.v974137 g r M 𝔲)
    (D' : w228282.v974137 g (r + n) M w036708) (hu : ∀ S', S' ∈ w036708 ↔ ∃ S ∈ 𝔲, S' = (v597811 r n)ᵀ * S * v597811 r n) {κ w : Fin n → ℂ}
    (hw : ∀ j, ex (w j / 2) = κ j + k) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (hX : v602423 T w ∈ w982834 g (r + n)) :
    (∀ j, κ j ∈ w397363 w340002 (D'.θ (v602423 T w))) ∧ ∀ E, (∀ i i', D.θ T i' / D.θ T i ∈ w397363 E (D'.θ (v602423 T w))) ∧
      ((∀ j, κ j ∈ E) → ∀ i i', D'.θ (v602423 T w) i' / D'.θ (v602423 T w) i ∈ w397363 E (D.θ T)) := by
  choose ρ hρ using w124897 (r := r) (n := n)
  choose ι w842246 ι2 using w782537 (r := r) n
  obtain ⟨c₀, h₀⟩ := ((a.b.w860498 g r M c 𝒯 hg).off T hT).2 none
  refine ⟨fun j => ?_, fun E => ⟨fun i i' => ?_, fun hE i i' => ?_⟩⟩
  · let o : w570889 (r + n) := some ⟨(Fin.natAdd r j, Fin.natAdd r j), le_rfl⟩
    have v1 : ∀ i, v821038 o (Fin.castAdd n i) = v821038 none i := fun i => by simp [o, v821038, w394704]
    have := w694924 D' w340002 hX (β := Finsupp.single (o, c₀) 1) (β' := Finsupp.single (none, c₀) 1)
      ⟨by simp, fun S' hS' => by
        obtain ⟨S, -, rfl⟩ := (hu S').1 hS'
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), w695911 (w916847 n), w695911 (w916847 n)]
        simp only [v1]; rfl⟩
    simp only [w544947, Finsupp.prod_single_index, pow_zero, pow_one] at this
    rw [w889847 a.l a.b.hB1 hT _ v1, w889847 a.l a.b.hB1 hT _ (o₁ := none) (fun _ => rfl), mul_div_mul_left _ _ h₀,
      Finset.prod_eq_single j (fun j' _ h => by simp [o, v821038, h, ex]) (by simp)] at this
    have e1 : v821038 o (Fin.natAdd r j) = 1 := by simp [o, v821038]
    simp only [e1, Rat.cast_one, one_mul, mul_one, hw] at this
    simp only [v821038, Option.elim, Rat.cast_zero, zero_mul, zero_div, ex, mul_zero, Complex.exp_zero,
      Finset.prod_const_one, div_one] at this
    simpa using sub_mem this (natCast_mem _ k)
  · have := w694924 D' E hX (w269490 (fun x => (ι x.1, x.2)) (fun S' hS' => by
      obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
      exact ⟨S, hS, fun x => by rw [w695911 (w916847 n)]; simp only [w842246]⟩) (D.hom i' i))
    have e : ∀ x : w247873 g r M, co M (v602423 T w) (ι x.1, x.2) = co M T x := fun x => by
      rw [w889847 a.l a.b.hB1 hT _ (w842246 x.1)]; simp [ι2, ex]
    simp only [w660983, e] at this
    exact this
  · have := w694924 D E hT (w269490 (fun x => (ρ x.1, x.2)) (fun S hS =>
      ⟨_, (hu _).2 ⟨S, hS, rfl⟩, fun x => by rw [w695911 (w916847 n)]; simp only [hρ]⟩) (D'.hom i' i))
    have e : co M (v602423 T w) = fun x => co M T (ρ x.1, x.2) * _ := funext fun x => w889847 a.l a.b.hB1 hT _ (hρ x.1) x.2
    have w975244 : ∀ β, w544947 (fun x : w247873 g (r + n) M => ∏ j, ex ((v821038 x.1 (Fin.natAdd r j) : ℂ) *
        (w j * v821038 x.1 (Fin.natAdd r j)) / 2)) β ∈ w397363 E (D.θ T) := fun β =>
      prod_mem fun x _ => pow_mem ((le_sup_left : _ ≤ w397363 E _) (prod_mem fun j _ => by
        rcases w276701 x.1 (Fin.natAdd r j) with h | h
        · simp [h, ex]
        · simp only [h, Rat.cast_one, one_mul, mul_one, hw]; exact add_mem (hE j) (natCast_mem E k))) _
    simp only [w660983] at this
    change w544947 _ _ / w544947 _ _ ∈ _
    rw [e, w674439, w674439, mul_div_mul_comm]
    exact mul_mem this (div_mem (w975244 _) (w975244 _))

theorem w850773 (a : w481439) (x : w037870) (y : w281848) : w560904 := by
  intro l1 _ _ al S g
  refine w143928.mono (w143928.v873474 (a.b.w043067 g) (w143928.v873474 (a.b.w866508 g) (w143928.v873474 (a.emb g) (al g)))) ?_
  rintro M M0 ⟨⟨c, 𝒯, hg⟩, mu, em, al⟩ w894543 f ⟨r, 𝔲, D, B⟩ n κ K w456038 w475049 w824431 w353047
  have w925231 := ((S.C B.D).base M M0 w894543).1
  let φ : w599178 r ℚ →ₗ[ℚ] w599178 (r + n) ℚ :=
    { toFun := fun S => (v597811 r n)ᵀ * S * v597811 r n
      map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp }
  have hu : ∀ S', S' ∈ 𝔲.map φ ↔ ∃ S ∈ 𝔲, S' = (v597811 r n)ᵀ * S * v597811 r n := fun S' =>
    ⟨fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩, fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩⟩
  have fr := (Submodule.equivMapOfInjective φ (fun S S' e => (w184195 (w916847 n) S).symm.trans
    ((congrArg (v597811 r n * · * (v597811 r n)ᵀ) e).trans (w184195 (w916847 n) S'))) 𝔲).finrank_eq
  generalize 𝔲.map φ = w036708 at hu fr
  obtain ⟨D'⟩ := mu (r + n) w036708 fun S' h => by
    obtain ⟨S, h', rfl⟩ := (hu S').1 h
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, (D.symm S h').eq, Matrix.mul_assoc]
  have hw : ∀ (k : ℕ) j, ∃ w, ex (w / 2) = κ j + k := fun k j => by
    have h0 : κ j + k ≠ 0 := fun h => w456038.transcendental j (by
      rw [eq_neg_of_add_eq_zero_left h]; exact (isAlgebraic_nat k).neg)
    refine ⟨Complex.log (κ j + k) / (Real.pi * Complex.I), ?_⟩
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [ex, ← Complex.exp_log h0, Complex.exp_log h0]
    convert Complex.exp_log h0 using 2
    field_simp
  choose w hw using hw
  obtain ⟨e1, e2⟩ := em r 𝔲 D n _ D' κ hu w456038 K w w475049 w824431 w353047 hw
  choose π τ w786875 w059865 using e1
  refine ⟨⟨r + n, w036708, D', B⟩, fun k p => (v602423 p.1 (w k), p.2), fun p hp => ?_, fun 𝒰 p hp => ?_⟩
  · have sd : ∀ r 𝔲 (D : w228282.v974137 g r M 𝔲), ∀ p ∈ B.X r, (f ⟨r, 𝔲, D, B⟩).v657442.sd p + Module.finrank ℚ 𝔲 + w810138.sd (v918804 p.1) =
        w457948 (w240665 𝔲 p.1) p.1 + B.E.sd (B.v687841 p) := fun r 𝔲 D p hp =>
      let L := (l1 g r B).1 𝔲 D.symm p hp
      (congrArg (· + _) (al r 𝔲 D w894543 B _ _ _ w925231 _ p (((l1 g r B).2 _ p).1 L.1).1 le_sup_right).2).trans L.2.2.2
    have ar : ∀ {s s' u t m m' e : ℕ}, s + u + t = m + e → s' + u + t = m' + e →
        (m' ≤ m + n → s' ≤ s + n) ∧ (m + n ≤ m' → s + n ≤ s') := by omega
    have s2 := fun k => ar (sd r 𝔲 D p hp) (by
      have t : v918804 (v602423 p.1 (w k)) = v918804 p.1 :=
        (w949853 a.l (w234461 a.l _ hp.1).1 (isSymm_diagonal _)).2.1.trans (w234461 a.l _ hp.1).2.1
      have := sd _ _ D' (v602423 p.1 (w k), p.2) ⟨(w059865 k _ hp.1).1, hp.2⟩
      rwa [← fr, w892357.v687841, t] at this)
    obtain ⟨w694113, k, w033666⟩ := e2 _ hp.1
    refine ⟨fun k => ⟨⟨(w059865 k _ hp.1).1, hp.2⟩, ?_, (s2 k).1 (w694113 k).2⟩, k, ((s2 k).1 (w694113 k).2).antisymm ((s2 k).2 w033666)⟩
    obtain ⟨u1, w780697⟩ := w906471 a hg D D' hu (hw k) hp.1 (w059865 k _ hp.1).1
    have n1 := D.v164908 hp.1
    have w570428 := D'.v164908 (w059865 k _ hp.1).1
    have w074350 := w925231.model.ne _ hp.2
    exact w910465 a.k.hRK w456038 w824431 w353047 (w039350 w570428 w074350) (w039350 n1 w074350) (fun j => w644550 w074350 (u1 j))
      (fun E => w109382 w570428 w074350 (w780697 E).1) fun E h => w109382 n1 w074350 ((w780697 E).2 h)
  · have hc : Countable (Subfield.closure (Set.range κ)) := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
    obtain ⟨⟨w942810, hm⟩, hd⟩ := a.b.w409611 g r M c 𝒯 hg
    have hd' := w754098 a.G.f.w177008 (fun i => ((x.w257646 B.D).2.1 _ (w925231.w499379 i).1).1) w925231.model.ne fun z h =>
      closure_mono (fun _ m => by exact ⟨m.1.1, fun i j => w633310 a x y _ _ M _ M0 w894543 m.2 j i⟩)
        ((x.w059456 B.D).2.2 ⊤ z ⟨h, fun _ _ _ _ => trivial, w581521.L.w889875⟩)
    obtain ⟨c₀, T, hT, ev⟩ := w114644 hm 𝒰 fun m => (hp m).1
    obtain ⟨w870404, T', hT', w521630⟩ := w114644 w925231.model 𝒰 fun m => (hp m).2
    obtain ⟨ξ, hξ⟩ := (a.k.w377134 _ K 𝒰 (fun m => Sum.elim (w810138.F.v343061 (co M) c₀ (p m).1) (w810138.F.v343061 ((S.C B.D).θ M) w870404 (p m).2))
      ((Algebraic.countable (Subfield.closure (Set.range κ)) ℂ).mono w353047).to_subtype).1
    obtain ⟨q, a1, a2, a3⟩ := w385455 hm hd (w374978 K) (fun m => (hp m).1) hT ev (hξ.comp Sum.inl)
    obtain ⟨q', w747348, w583709, w462446⟩ := w385455 w925231.model hd' (w374978 K) (fun m => (hp m).2) hT' w521630 (hξ.comp Sum.inr)
    rw [← Sum.elim_comp_inl_inr ξ, show ξ ∘ _ = _ from a3.symm, show ξ ∘ _ = _ from w462446.symm] at hξ
    have w206100 := (ev.and w521630).mono fun m h => And.intro h.1.1 h.2.1
    obtain ⟨N, hN⟩ := w995024 D
    obtain ⟨N', hN'⟩ := w995024 D'
    refine ⟨(q, q'), ⟨⟨a1, w747348⟩, ?_⟩, fun k => ⟨⟨(w059865 k _ a1).1, w747348⟩, ?_⟩⟩ <;> rintro _ ⟨j, P, h1, h2, rfl⟩
    · have := w094443 hN id (t := fun _ => 1) (fun _ => K.one_mem) hξ w206100 a2 w583709 h1 h2
      simp only [id, mul_one] at this
      exact this
    · have := w094443 hN' (π k) (w786875 k) hξ w206100 a2 w583709 h1 fun m => w374978 K (h2 m)
      simp only [← (w059865 k _ a1).2, fun m => funext fun i => ((w059865 k _ (hp m).1).2 i).symm] at this
      exact this
end w175273.w915989

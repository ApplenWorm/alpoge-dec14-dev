import P.M47458
import P.M42012
import P.M37088

set_option autoImplicit false
noncomputable section
namespace w175273.T
open Matrix w581521 w581521.w234091 w581521.w234091.w544874 w892357
open w810138 (w300491 w478944)
open w810138.F (v556251 w357546 w340002)
open w228282 (w228578 w982834 co v482476)
open w228282.C (w203803)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

section
variable {κ κ₂ : Type} {π₁ π₂ : κ₂ → κ} {a a' b b' : κ → ℂ} {u : κ} (w592866 : ∀ k, ∃ i, π₁ i = k ∧ π₂ i = u) (hu : b u ≠ 0)
include w592866 hu
theorem w817565 (h : w478944 (fun i => a (π₁ i) * b (π₂ i)) fun i => a' (π₁ i) * b' (π₂ i)) (n : a ≠ 0) : w478944 a a' := by
  obtain ⟨s, -, e⟩ := w203803 h
  have e : a = (s * b' u / b u) • a' := funext fun k => by
    obtain ⟨i, rfl, rfl⟩ := w592866 k
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, congrFun e i, Pi.smul_apply, smul_eq_mul]
    ring
  exact w203803 ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem w610776 {K : Subfield ℂ} (h : ∀ i j, a (π₁ j) * b (π₂ j) / (a (π₁ i) * b (π₂ i)) ∈ K) (i j : κ) : a j / a i ∈ K := by
  obtain ⟨i, rfl, v⟩ := w592866 i
  obtain ⟨j, rfl, w⟩ := w592866 j
  have := h i j
  rwa [v, w, mul_div_mul_right _ _ hu] at this
end

section
variable (a : w481439) (x : w037870) {B : w892357 g} {𝔲 : w228282.Sub r} (𝒟 : w228282.v974137 g r M 𝔲) {κ : Type} [Fintype κ] {θ : w295602 B.D.n ℝ → κ → ℂ}
  {𝒯 : Finset (Finset κ)} (b : B.D.Base M θ 𝒯) {p z : B.P r} (m : p ∈ B.X r) (h : z ∈ w059429 M {p})
include a 𝒟 m h in
theorem v609327 {T} (t : T ∈ w228282.v460018 (v482476 g 𝔲) p.1) : ∃ w ∈ w059429 M {((T, p.2) : B.P r)}, w.1 ∈ w228282.v460018 (v482476 g 𝔲) z.1 ∧ B.v687841 w = B.v687841 z := by
  obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := h
  have i := w228282.w822929 a.l u
  have w := ((w228282.w120770 a.G a.l i ((a.l.w207139 g r _ ((a.l.w051665 g r).2.2.1 γ i).1).2.1 𝔲)).2.2 _ m.1).2.2.1.le ⟨T, t, rfl⟩
  refine ⟨_, ⟨γ, u, δ, v, _, rfl, rfl⟩, w, ?_⟩
  obtain ⟨S, -, e⟩ := (w228282.C.w251867 a.l 𝒟.symm (w228282.w893910 a.G a.l i m.1)).le w
  refine congrArg (fun τ => v780494 B.e (B.π τ) _) (show w228282.v918804 (w810138.v089970 γ.1 T) = _ from ?_)
  rw [e]
  ext i j
  simp [w228282.v918804, w228282.v394629]
include a x b m h in
theorem w245987 : z ∈ B.X r ∧ w478944 (w228768 𝒟.θ θ p) (w228768 𝒟.θ θ z) := by
  obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := h
  have d := v286093.w688049 (((x.lv _ M).1 δ).1 v).1 m.2
  exact ⟨⟨w228282.w893910 a.G a.l (w228282.w822929 a.l u) m.1, d⟩, w390009 (𝒟.w626171 a.G a.l u m.1) ((b.sep _ m.2 _ d).2 ⟨δ, v, rfl⟩)⟩
include a x b in
theorem w412949 (i) : ContinuousOn (fun p => w228768 𝒟.θ θ p i) (B.X r) :=
  ContinuousOn.mul (ContinuousOn.comp (g := fun T => 𝒟.θ T i.1) (fun _ t => (w228282.C.w835930 a.b.hB1 t _).continuousAt.continuousWithinAt)
    continuousOn_fst fun _ t => t.1) (((x.w257646 _).2.1 _ (b.w499379 i.2).1).1.comp continuousOn_snd fun _ t => t.2)
end

theorem w634715 (a : w481439) (x : w037870) (y : w281848) (l1 : w436873) (w914363 : w918180) (al : w809032) (w481204 : w882513) (w731930 : w616915) : w954978 := by
  refine fun g => w228282.w143928.mono (w228282.w143928.v873474 (a.b.w043067 g) (w228282.w143928.v873474 (a.b.w043067 (g + g)) (w228282.w143928.v873474 (a.b.w866508 (g + g))
    (w228282.w143928.v873474 (al (g + g)) (w914363 (g + g)))))) ?_
  rintro M m0 ⟨⟨c, 𝒮, hg⟩, ⟨c₂, w061222, hg₂⟩, mu, al, w914363⟩ w894543 r 𝔲 w036708 𝒟 w767104 B B' E₂ e₂ 𝔥 G κ κ' _ _ θ θ' 𝒯 w942810 K p₂ b b' le cm w738687 w707706
  generalize hW : {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ w059429 M {p.1}, ∃ z' ∈ w059429 M {p.2}, v033979 B B' e₂ 𝔥 G z z'} = W
  have w487940 : ∀ p, p ∈ W ↔ (p.1 ∈ B.X r ∧ p.2 ∈ B'.X r) ∧ ∃ z ∈ w059429 M {p.1}, ∃ z' ∈ w059429 M {p.2}, v033979 B B' e₂ 𝔥 G z z' :=
    fun p => hW ▸ Iff.rfl
  have w785121 : W ⊆ B.X r ×ˢ B'.X r := fun p h => ((w487940 p).1 h).1
  have w841755 := a.b.w860498 g r M c 𝒮 hg
  have w355964 := a.b.w860498 _ (r + r) M c₂ w061222 hg₂
  obtain ⟨π₁, π₂, hπ, w592866⟩ := (a.b.hB1 g r).2 g r M
  obtain ⟨B₂, e, w855738⟩ : ∃ (B₂ : w892357 (g + g)) (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n), w028215 e :=
    let ⟨D, e, w855738⟩ := y.pd B.D B'.D
    let ⟨S, ρ, π, s⟩ := y.w728920 (g + g)
    let ⟨E, f, q⟩ := y.pd S D
    ⟨⟨D, S, E, ρ, π, f, s, q⟩, e, w855738⟩
  obtain ⟨-, _, w731930⟩ := w731930 g r B B' B₂ e E₂ e₂ w855738 p₂
  obtain ⟨U, -, w731930⟩ := w731930 G
  replace w731930 := w731930 𝔥
  let J : B.P r × B'.P r → B₂.P (r + r) := fun p => (w228578 p.1.1 p.2.1, v780494 e p.1.2 p.2.2)
  have w165267 : ∀ p, J p ∈ B₂.X (r + r) ↔ p ∈ B.X r ×ˢ B'.X r := fun p =>
    (and_congr ((a.l.w055765 g r g r).1 _ _).1 (w855738.2.1 _ _)).trans and_and_and_comm
  have ad := fun Z => ((l1 _ (r + r) B₂).2 (𝔥, U) Z).1
  have sp : ∀ Z, w668408 (B := B₂) (𝔥, U) Z → ∃ p ∈ W, Z = J p ∧ v033979 B B' e₂ 𝔥 G p.1 p.2 := fun ⟨Z, w⟩ h => by
    obtain ⟨T, T', rfl, -⟩ := w707706 Z h.1
    obtain ⟨w, w', rfl⟩ := w133794 e w
    have t := (w731930 (T, w) (T', w')).1 h
    exact ⟨((T, w), (T', w')), (w487940 _).2 ⟨(w165267 ((T, w), (T', w'))).1 ⟨h.1.1, ((B₂.w938532.2.1 _ _).1 h.2.1).2⟩,
      _, ⟨1, one_mem _, 1, one_mem _, _, rfl, Prod.ext (w228282.v834731 _).symm (v286093.v834731 _).symm⟩,
      _, ⟨1, one_mem _, 1, one_mem _, _, rfl, Prod.ext (w228282.v834731 _).symm (v286093.v834731 _).symm⟩, t⟩, rfl, t⟩
  have w175595 : ∀ p ∈ B.X r ×ˢ B'.X r, co M (J p).1 = fun k => co M p.1.1 (π₁ k) * co M p.2.1 (π₂ k) := fun p h =>
    funext (hπ _ h.1.1 _ h.2.1)
  have s1 := fun u k => w592866 k (none, u) (.inr rfl)
  have s2 := fun u k => (w592866 (none, u) k (.inl rfl)).imp fun _ => And.symm
  have n1 := fun p (h : p ∈ B.X r ×ˢ B'.X r) => w228282.C.w875545 w841755 h.1.1
  have w570428 := fun p (h : p ∈ B.X r ×ˢ B'.X r) => w228282.C.w875545 w841755 h.2.1
  have w074350 := fun p (h : p ∈ B.X r ×ˢ B'.X r) => w016688 (b.model.ne _ h.1.2) (b'.model.ne _ h.2.2)
  have cl : v556251 (B.X r ×ˢ B'.X r) (w357546 fun p => w504903 (w228768 𝒟.θ θ p.1) (w228768 w767104.θ θ' p.2)) W := by
    obtain rfl | ⟨p₀, h₀⟩ := W.eq_empty_or_nonempty
    · exact w844588.2 ⟨w785121, fun _ _ _ => ⟨0, 1, MvPolynomial.isHomogeneous_one _ _, nofun, by simp⟩⟩
    obtain ⟨-, z₀, -, w378399, -, t₀⟩ := (w487940 _).1 h₀
    obtain ⟨o, w⟩ := ad _ ((w731930 _ _).2 t₀)
    obtain ⟨w002542⟩ := mu (r + r) ⊥ fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
    obtain ⟨n, Θ, w111452, b₂⟩ := x.base B₂.D M m0 w894543
    have c0 := ((((w914363 _ _ w002542 w894543 B₂ _ Θ w111452 b₂).2.1 ⊤).1 _).1 (al _ _ w002542 w894543 B₂ _ Θ w111452 b₂ _ _ o (LieSubalgebra.lieSpan_le.2 (by
      rintro _ ⟨S, h, rfl⟩
      simp [(Submodule.mem_bot ℚ).1 h]))).1.1).1
    have c1 : v556251 (B.X r ×ˢ B'.X r) (w357546 fun p => w504903 (Θ (w426023 e p.1.2 p.2.2)) (w504903 (co M p.1.1) (co M p.2.1))) W :=
      w876644 c0 J (fun i => (i.2, π₁ i.1, π₂ i.1)) w785121 fun p h => ⟨(w165267 p).2 h, fun i => by
        rw [w892357.w228768, w175595 p h, mul_comm]; rfl, (w487940 p).trans ((and_iff_right h).trans ⟨?_, ?_⟩)⟩
    · have c2 := w736605 x w855738 w894543 b b' b₂ _ _ (fun p h => ⟨h.1.2, h.2.2, w016688 (n1 p h) (w570428 p h)⟩) c1
      have w915672 := v467982 a.l a.b.hB1 𝒟 (·.1.1) (fun p h => ⟨h.1.1, w016688 (w570428 p h) (w074350 p h)⟩) (fun p h T t => by
        obtain ⟨m, z, u, z', u', v⟩ := (w487940 p).1 h
        obtain ⟨w, k, w456038, w475049⟩ := v609327 a 𝒟 m.1 u t
        obtain ⟨_, _, q, w303567⟩ := w707706 _ v.1
        obtain ⟨rfl, rfl⟩ := w228282.LT.w605654.w857999 q
        exact ⟨((T, p.1.2), p.2), (w487940 _).2 ⟨⟨⟨t.1, m.1.2⟩, m.2⟩, w, k, z', u',
          w303567 _ w456038 _ (w228282.w529582 _ (w245987 a x w767104 b' m.2 u').1.1), w475049 ▸ v.2⟩, rfl, rfl⟩)
        (w003400 c2 (fun i => (i.2.1, i.2.2, i.1)) fun p i => by simp only [w504903]; ring)
      have w905775 := v467982 a.l a.b.hB1 w767104 (·.2.1) (fun p h => ⟨h.2.1, w016688 (b := w504903 _ _) (a := 𝒟.θ p.1.1) (𝒟.model.ne _ h.1.1) (w074350 p h)⟩)
        (fun p h T t => by
        obtain ⟨m, z, u, z', u', v⟩ := (w487940 p).1 h
        obtain ⟨w, k, w456038, w475049⟩ := v609327 a w767104 m.2 u' t
        obtain ⟨_, _, q, w303567⟩ := w707706 _ v.1
        obtain ⟨rfl, rfl⟩ := w228282.LT.w605654.w857999 q
        exact ⟨(p.1, (T, p.2.2)), (w487940 _).2 ⟨⟨m.1, t.1, m.2.2⟩, z, u, w, k,
          w303567 _ (w228282.w529582 _ (w245987 a x 𝒟 b m.1 u).1.1) _ w456038, w475049 ▸ v.2⟩, rfl, rfl⟩)
        (w003400 w915672 (fun i => (i.2.1, i.1, i.2.2)) fun p i => by simp only [w504903]; ring)
      exact w003400 w905775 (fun i => ((i.2.1, i.2.2.1), i.1, i.2.2.2)) fun p i => by simp only [w504903, w892357.w228768]; ring
    · rintro ⟨z, u, z', u', t⟩
      have m : (z, z') ∈ B.X r ×ˢ B'.X r := ⟨(w245987 a x 𝒟 b h.1 u).1, (w245987 a x w767104 b' h.2 u').1⟩
      obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := u
      obtain ⟨γ', u', δ', v', _, rfl, rfl⟩ := u'
      obtain ⟨s, s0, q⟩ := w203803 (w390009 (((w841755.mem γ).1 u).2 _ h.1.1) (((w841755.mem γ').1 u').2 _ h.2.1))
      obtain ⟨β, k, k'⟩ := w355964.sep _ ((w165267 _).2 m).1 _ ((w165267 p).2 h).1 (by
        rw [w175595 _ m, w175595 p h]; exact ⟨s, s0, funext fun i => congrFun q (_, _)⟩)
      refine ⟨β, k, _, inv_mem ((w005403 w855738 x.lv w894543 _).2 ⟨δ, v, δ', v', rfl⟩), _, (w _).2 ((w731930 _ _).2 t), Prod.ext k' ?_⟩
      change w426023 e _ _ = v089970 _ (w426023 e (v089970 δ _) (v089970 δ' _))
      rw [← w055416, ← v286093.w963817, inv_mul_cancel, v286093.v834731]
    · rintro ⟨β, k, δ, v, Z, t, q⟩
      obtain ⟨z, m, rfl, t'⟩ := sp Z ((w Z).1 t)
      have m := w785121 m
      have pa := w203803 (((w355964.mem β).1 k).2 _ ((w165267 z).2 m).1)
      rw [← show (J p).1 = w810138.v089970 β.1 (J z).1 from congrArg Prod.fst q, w175595 p h, w175595 z m] at pa
      obtain ⟨u, hu⟩ := (w841755.off _ h.1.1).2 none
      obtain ⟨u', hu'⟩ := (w841755.off _ h.2.1).2 none
      obtain ⟨γ, i, j⟩ := w841755.sep _ h.1.1 _ m.1.1 (w817565 (s1 u') hu' pa (n1 p h))
      obtain ⟨γ', i', j'⟩ := w841755.sep _ h.2.1 _ m.2.1 (w817565 (b' := co M z.1.1) (s2 u) hu (by simpa only [mul_comm] using pa) (w570428 p h))
      obtain ⟨α, f, α', f', d⟩ := (w005403 w855738 x.lv w894543 _).1 (inv_mem v)
      have d2 : w426023 e z.1.2 z.2.2 = w426023 e (v089970 α p.1.2) (v089970 α' p.2.2) := by
        rw [← w055416, ← d, show w426023 e p.1.2 p.2.2 = v089970 δ (J z).2 from congrArg Prod.snd q, ← v286093.w963817, inv_mul_cancel,
          v286093.v834731]; rfl
      obtain ⟨d3, w485701⟩ := (w584070 _ _ _ _).1 d2
      exact ⟨_, ⟨γ, i, α, f, _, rfl, Prod.ext j d3⟩, _, ⟨γ', i', α', f', _, rfl, Prod.ext j' w485701⟩, t'⟩
  obtain ⟨w456038, w475049⟩ := a.G.f.w177008 _ _ (B.X r ×ˢ B'.X r) fun p => w504903 (w228768 𝒟.θ θ p.1) (w228768 w767104.θ θ' p.2)
  refine (w456038 W cl).2.1 K (w475049 K W {p ∈ W | ∀ i j, w504903 (w228768 𝒟.θ θ p.1) (w228768 w767104.θ θ' p.2) i / w504903 (w228768 𝒟.θ θ p.1) (w228768 w767104.θ θ' p.2) j ∈ K}
    (fun _ h => h.1) (fun p h => ⟨w016688 (w016688 (𝒟.model.ne _ (w785121 h.1).1.1) (b.model.ne _ (w785121 h.1).1.2))
      (w016688 (w767104.model.ne _ (w785121 h.1).2.1) (b'.model.ne _ (w785121 h.1).2.2)), fun _ _ => h.2 _ _⟩) fun f hf z0 p h => ?_)
  obtain ⟨m, z, u, z', u', t⟩ := (w487940 p).1 h
  obtain ⟨m1, w087246⟩ := w245987 a x 𝒟 b m.1 u
  obtain ⟨w066881, w105579⟩ := w245987 a x w767104 b' m.2 u'
  refine (w228282.w858241 hf (b := (z, z')) (w390009 w087246 w105579)).1 ?_
  let π : B₂.P (r + r) → B.P r × B'.P r := fun Z =>
    ((Z.1.submatrix (w228282.w573246 g r g r ∘ .inl) (w228282.w573246 g r g r ∘ .inl), fun i => Z.2 (e (.inl i))),
      (Z.1.submatrix (w228282.w573246 g r g r ∘ .inr) (w228282.w573246 g r g r ∘ .inr), fun i => Z.2 (e (.inr i))))
  have πJ : ∀ p, π (J p) = p := fun p => Prod.ext (Prod.ext (Matrix.ext fun i j => by simp [π, J, w228578]) (w243096 _ _))
    (Prod.ext (Matrix.ext fun i j => by simp [π, J, w228578]) (w878830 _ _))
  obtain ⟨N, hN⟩ := w228282.C.w995024 𝒟
  obtain ⟨N', hN'⟩ := w228282.C.w995024 w767104
  obtain ⟨k, P, -, -, rfl⟩ := hf
  refine closure_minimal (t := {0}) (Set.image_subset_iff.2 z0) isClosed_singleton
    ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
      ((w412949 a x 𝒟 b i.1).comp continuousOn_fst fun _ t => t.1).mul ((w412949 a x w767104 b' i.2).comp continuousOn_snd fun _ t => t.2))
      (z, z') (show (z, z') ∈ B.X r ×ˢ B'.X r from ⟨m1, w066881⟩)).mono fun _ h => w785121 h.1).mem_closure_image ?_)
  rw [← πJ (z, z')]
  refine map_mem_closure (f := π) (((continuous_fst.matrix_submatrix _ _).prodMk (by fun_prop)).prodMk
    ((continuous_fst.matrix_submatrix _ _).prodMk (by fun_prop))) (w481204 _ _ B₂ M c₂ w061222 hg₂ _ _ ((w731930 _ _).2 t)) fun Z h => ?_
  obtain ⟨w, i, rfl, -⟩ := sp Z (((ad _ ((w731930 _ _).2 t)).2 Z).1 h.1)
  have j := w785121 i
  obtain ⟨c1, c2⟩ := (v747052.w771248 w855738).1 h.2.2
  have q := fun i j => le (h.2.1 i j)
  rw [w175595 w j] at q
  obtain ⟨v, w573381⟩ := (w841755.off _ j.1.1).2 none
  obtain ⟨v', hv'⟩ := (w841755.off _ j.2.1).2 none
  rw [πJ]
  exact ⟨i, w006063 (w006063 (fun _ _ => w228282.C.w141389 hN (n1 w j) (w610776 (s1 v') hv' q) _ _) (cm _ c1))
    (w006063 (fun _ _ => w228282.C.w141389 hN' (w570428 w j) (w610776 (s2 v) w573381 (by simpa only [mul_comm] using q)) _ _) (w738687 _ c2))⟩
end w175273.T

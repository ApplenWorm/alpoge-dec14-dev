import P.M10108
import P.M36625
import P.M14452
import P.M72383
import P.M02356

set_option autoImplicit false
noncomputable section
namespace w175273.T
open Matrix w581521 w581521.w234091 w581521.w234091.w544874 w892357 w837530 w837530.w337339
open w399838 (w524132 A w671894 w547025)
open w810138 (w478944)
open w228282 (w228578 co v454453)
open w228282.C (w203803 w864450)
variable {g r M : ℕ}

theorem w817542 {𝔲 : w228282.Sub r} (𝒟 : w228282.v974137 g r M 𝔲) {c c'} (h : w478944 c c') : w478944 (v454453 𝒟.α c) fun i => ∏ k, c' k ^ 𝒟.α i k := by
  obtain ⟨N, n⟩ : ∃ N, ∀ i, (𝒟.α i).degree = N :=
    (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => (𝒟.hom i j).1⟩
  exact (funext fun i => Finsupp.prod_fintype _ _ fun _ => pow_zero _ : v454453 𝒟.α c' = _) ▸ w228282.C.w225183 n h
theorem w708655 {κ ι : Type} {a a' : κ → ℂ} {b : ι → ℂ} {w} (h : w478944 a a') (p : w478944 (w504903 a b) w) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ i, w i = a' i.1 * (s • b) i.2 :=
  let ⟨s, u, v⟩ := w864450 (w390009 (w203803 h) ⟨1, one_ne_zero, (one_smul _ _).symm⟩) p
  ⟨s, u, fun i => (congrFun v i).trans (mul_left_comm _ _ _)⟩

variable {B B' : w892357 g} {B₂ : w892357 (g + g)} {E₂ : w063846} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n} {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n}
theorem w883369 (w855738 : w028215 e) {u} (h : u ∈ B₂.D.X) : (fun i => u (e (.inl i))) ∈ B.D.X ∧ (fun i => u (e (.inr i))) ∈ B'.D.X := by
  obtain ⟨_, _, rfl⟩ := w133794 e u
  rwa [w243096, w878830, ← w719340 w855738]
theorem w243459 (x : w037870) (w855738 : w028215 e) (w894543 : 3 ∣ M) {𝔲 w036708 : w228282.Sub r} (𝒟 : w228282.v974137 g r M 𝔲) (w767104 : w228282.v974137 g r M w036708) {𝒮 w061222}
    (w841755 : w228282.w521616 g r M 𝒮) (w355964 : w228282.w521616 (g + g) (r + r) M w061222) {π₁ π₂ : w228282.w247873 (g + g) (r + r) M → w228282.w247873 g r M}
    (hπ : ∀ T ∈ w228282.w982834 g r, ∀ T' ∈ w228282.w982834 g r, ∀ k, co M (w228578 T T') k = co M T (π₁ k) * co M T' (π₂ k))
    (w592866 : ∀ k k' : w228282.w247873 g r M, k.1 = none ∨ k'.1 = none → ∃ i, π₁ i = k ∧ π₂ i = k') {n n' n₂ : ℕ} {θ : _ → Fin n → ℂ} {θ' : _ → Fin n' → ℂ}
    {Θ : _ → Fin n₂ → ℂ} {𝒯 w942810 w111452} (b : B.D.Base M θ 𝒯) (b' : B'.D.Base M θ' w942810) (b₂ : B₂.D.Base M Θ w111452) {𝔥 U} {G : w508236 E₂.n} {W}
    (w731930 : ∀ (z : B.P r) (z' : B'.P r), w668408 (B := B₂) (𝔥, U) (w228578 z.1 z'.1, v780494 e z.2 z'.2) ↔ v033979 B B' e₂ 𝔥 G z z')
    (w : ∀ z, z ∈ W ↔ w668408 (B := B₂) (𝔥, U) z) (w707706 : ∀ X, w228282.w668408 𝔥 X → ∃ T T', X = w228578 T T')
    (v : (Fin 𝒟.n × Fin n → ℂ) × (Fin w767104.n × Fin n' → ℂ)) :
    (∃ z z', v033979 B B' e₂ 𝔥 G z z' ∧ w478944 (w228768 𝒟.θ θ z) v.1 ∧ w478944 (w228768 w767104.θ θ' z') v.2) ↔ ∃ (c c' : _ → ℂ) (η : _ → ℂ) (t : _ → ℂ) (t' : _ → ℂ),
      (∃ p ∈ w059429 M W, w478944 (w228768 (co M) Θ p) fun i => c (π₁ i.1) * c' (π₂ i.1) * η i.2) ∧
      w547025 B₂.D.X Θ (fun y => θ fun i => y (e (.inl i))) (η, t) ∧ w547025 B₂.D.X Θ (fun y => θ' fun i => y (e (.inr i))) (η, t') ∧
      (∀ i, v.1 i = (∏ k, c k ^ 𝒟.α i.1 k) * t i.2) ∧ ∀ i, v.2 i = (∏ k, c' k ^ w767104.α i.1 k) * t' i.2 := by
  have mm : ∀ (z : B.P r) (z' : B'.P r), v033979 B B' e₂ 𝔥 G z z' → (z.1 ∈ w228282.w982834 g r ∧ z'.1 ∈ w228282.w982834 g r) ∧ w426023 e z.2 z'.2 ∈ B₂.D.X :=
    fun z z' t => ⟨(w228282.LT.w605654.w505129 _ _).1 t.1.1, ((B₂.w938532.2.1 _ _).1 ((w731930 _ _).2 t).2.1).2⟩
  have w785338 : ∀ {κ : Type} (c : κ → ℂ), w478944 c c := fun c => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨z, z', t, q, q'⟩
    obtain ⟨⟨m, m'⟩, m₂⟩ := mm z z' t
    obtain ⟨s, s0, q⟩ := w708655 (w817542 𝒟 (w785338 _)) q
    obtain ⟨s', w906271, q'⟩ := w708655 (w817542 w767104 (w785338 _)) q'
    refine ⟨co M z.1, co M z'.1, Θ (w426023 e z.2 z'.2), s • θ z.2, s' • θ' z'.2, ⟨(w228578 z.1 z'.1, v780494 e z.2 z'.2), ⟨1, one_mem _, 1, one_mem _, _,
      (w _).2 ((w731930 _ _).2 t), Prod.ext (w228282.v834731 _).symm (v286093.v834731 _).symm⟩, 1, one_ne_zero, funext fun i => ?_⟩,
      ⟨_, m₂, 1, s, one_ne_zero, s0, ?_⟩, ⟨_, m₂, 1, s', one_ne_zero, w906271, ?_⟩, q, q'⟩
    · rw [one_smul, ← hπ _ m _ m']; rfl
    all_goals simp only [one_smul, w243096, w878830]
  rintro ⟨c, c', η, t, t', ⟨_, ⟨β, k, δ, l, ⟨T, u⟩, o, rfl⟩, pa⟩, ⟨u₁, n₁, s₁, r₁, i₁, j₁, q₁⟩, ⟨w188269, n₂, s₂, r₂, i₂, j₂, q₂⟩, q, q'⟩
  replace o := (w _).1 o
  obtain ⟨T, T', rfl⟩ := w707706 T o.1
  obtain ⟨u, u', rfl⟩ := w133794 e u
  have w317680 := (w731930 (T, u) (T', u')).1 o
  obtain ⟨⟨m, m'⟩, m₂⟩ := mm _ _ w317680
  replace pa := w864450 (w390009 (((w355964.mem β).1 k).2 _ o.1.1)
    ((b₂.sep _ m₂ _ (v286093.w688049 (((x.lv _ M).1 δ).1 l).1 m₂)).2 ⟨δ, l, rfl⟩)) pa
  have n1 := w228282.C.w875545 w355964 o.1.1
  have w570428 := b₂.model.ne _ m₂
  obtain ⟨i, hi⟩ := Function.ne_iff.1 n1
  obtain ⟨j, hj⟩ := Function.ne_iff.1 w570428
  have p1 := v132842 (a' := fun k => c (π₁ k) * c' (π₂ k)) (fun k => ⟨(k, j), rfl, rfl⟩) hj pa n1
  have p2 := v132842 (π₁ := Prod.snd) (π₂ := Prod.fst) (a' := η) (b' := fun k => c (π₁ k) * c' (π₂ k)) (fun k => ⟨(i, k), rfl, rfl⟩) hi
    (pa.imp fun s h => ⟨h.1, funext fun k => (mul_comm _ _).trans ((congrFun h.2 k).trans (congrArg (s * ·) (mul_comm _ _)))⟩) w570428
  rw [show co M (w228578 T T') = _ from funext (hπ _ m _ m')] at p1
  obtain ⟨i, hi⟩ := (w841755.off _ m).2 none
  obtain ⟨i', hi'⟩ := (w841755.off _ m').2 none
  have w042049 := v132842 (fun k => w592866 k (none, i') (.inr rfl)) hi' p1 (w228282.C.w875545 w841755 m)
  have w182631 := v132842 (b' := c) (a' := c') (fun k => (w592866 (none, i) k (.inl rfl)).imp fun _ => And.symm) hi (by simpa only [mul_comm] using p1)
    (w228282.C.w875545 w841755 m')
  have w983981 : ∀ v ∈ B₂.D.X, ∀ s : ℂ, s ≠ 0 → η = s • Θ v → w478944 (θ u) (θ fun i => v (e (.inl i))) ∧
      w478944 (θ' u') (θ' fun i => v (e (.inr i))) := fun v n s s0 h => by
    obtain ⟨γ, d, rfl⟩ := (b₂.sep _ m₂ _ n).1 (w864450 p2 (w203803 ⟨s, s0, h⟩))
    obtain ⟨ε, d1, ε', d2, rfl⟩ := (w005403 w855738 x.lv w894543 _).1 d
    have := (w719340 w855738 _ _).1 m₂
    exact ⟨(b.sep _ this.1 _ (w883369 w855738 n).1).2 ⟨ε, d1, by rw [w055416, w243096]⟩, (b'.sep _ this.2 _ (w883369 w855738 n).2).2 ⟨ε', d2, by rw [w055416, w878830]⟩⟩
  exact ⟨_, _, w317680, (funext q).symm.subst (w390009 (w817542 𝒟 w042049) (w864450 (w983981 _ n₁ _ i₁ (congrArg Prod.fst q₁)).1 ⟨_, j₁, congrArg Prod.snd q₁⟩)),
    (funext q').symm.subst (w390009 (w817542 w767104 w182631) (w864450 (w983981 _ n₂ _ i₂ (congrArg Prod.fst q₂)).2 ⟨_, j₂, congrArg Prod.snd q₂⟩))⟩

set_option maxHeartbeats 400000 in
theorem w901739 (a : w481439) (x : w037870) (l1 : w436873) (go : w228282.w928204 8) (mu : w056784.w494990) (w942729 : w399838.w651187.w349564)
    (fa : ∀ S, v116446 S → ∀ g M, w056784.v080436 8 g M → ∀ i : w529675 g M, Nonempty (w417289 S i)) : w600799 := by
  rintro F S w322294 ⟨pd, ht⟩ g M lv ⟨r, 𝔲, 𝒟, B⟩ f R ⟨w785716, w537118⟩ w036708 w767104 B' E₂ e₂ 𝔥 G ⟨ft', sa'⟩ p₂ s₂ w479423 ⟨N, w110838, w807418⟩ w707706
  dsimp only at *
  have w779923 := w322294.w779923.tow265480
  obtain ⟨w774495, w011638, rR, w202300⟩ := w056784.w863139.w641148 lv w785716.1
  replace w774495 : w524132 R := w774495
  have w894543 : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (w299695.w633640 9 (g + 65536)))).trans lv.2
  obtain ne | ⟨z₀, w378399, t₀⟩ := (em (∃ z z' : _ × _, v033979 (r := r) B B' e₂ 𝔥 G z z')).symm
  · exact fun _ _ _ _ _ ⟨z, z', t, _⟩ => absurd ⟨z, z', t⟩ ne
  have w678882 : R + R ≤ F R := (w399838.K.w294069 w774495 _).trans ((w837530.w599283 (by omega) R).trans (w779923.le R))
  have a2 := w576097 w779923 (F R)
  have a7 : F (F R) ≤ F^[5] (F (F R)) := w805401 w779923 (Nat.zero_le 5) _
  have w972796 := w785716.1.2
  obtain ⟨D₂, e, w855738, sd⟩ := pd B.D B'.D R w537118.1 sa'.1
  obtain ⟨B₂, rfl, w582664⟩ := w322294.w678970 (g + g) D₂ (F R) (by omega) sd
  obtain ⟨U, w116464, w731930⟩ := w836661 (r := r) a x w942729 w779923 w322294.red w855738 p₂ (w128656 w537118 (by omega)) (w128656 sa' (by omega)) w582664 (w899648 s₂ (by omega)) G
  replace w116464 := w116464 N (by omega) _ (L.w115923 t₀.2) w807418
  replace w731930 := w731930 𝔥
  have fin : A 1 (F (F^[5] (F (F R)))) ≤ w399838.w733626 F R := ((w837530.w599283 (by omega) _).trans (w779923.le _)).trans
    ((w922984 w779923 (w922984 w779923 (m := 7) le_rfl)).trans (w805401 w779923 (by omega) R))
  generalize F^[5] _ = Y at a7 w116464 fin
  have w959806 := w576097 w779923 Y
  have y : w524132 Y := le_trans w774495 (by omega)
  obtain ⟨c, 𝒮, hg⟩ := (go g).up M lv
  obtain ⟨c₂, w061222, hg₂⟩ := (go (g + g)).v863677 M lv
  have w841755 := a.b.w860498 g r M c 𝒮 hg
  have w355964 := a.b.w860498 _ (r + r) M c₂ w061222 hg₂
  obtain ⟨π₁, π₂, hπ, w592866⟩ := (a.b.hB1 g r).2 g r M
  obtain ⟨w002542, d1, d2⟩ := mu _ M c₂ w061222 hg₂ (r + r) ⊥ (F R) sd.1 (by omega) (by omega) (by omega)
    (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero) bot_le
  have w033666 := (w029068 w779923 (m := 1) (R := R) (k := 4) sd.1 le_rfl).trans a7
  obtain ⟨f₂⟩ := fa S w322294.w596958 _ M lv.v863677 ⟨r + r, ⊥, w002542, B₂⟩
  have H := ht _ M lv.v863677 _ f₂ Y ⟨⟨⟨w785716.1.1.trans (by omega), show g + g + (r + r) ≤ Y by omega⟩, d1.trans w033666, fun i => (d2 i).trans w033666, bot_le⟩,
    w128656 w582664 a7⟩ (𝔥, U) _ ((w731930 _ _).2 t₀) ⟨w228282.w622667 w479423 (by omega), w116464⟩
  have w := (((l1 _ (r + r) B₂).2 (𝔥, U) _).1 ((w731930 _ _).2 t₀)).2
  have w234606 : w399838.v080436 M Y := ⟨lv.1, w894543, by omega⟩
  have w563522 := w899648 w537118.1 (show R ≤ Y by omega)
  have w609189 := w899648 sa'.1 (show R ≤ Y by omega)
  have w392112 := w899648 w582664.1 a7
  obtain ⟨α, w456038, w475049, w303567⟩ := w314679 (fun i => e (.inl i)) y (fun u h => (w883369 w855738 h).1) fun u v => by
    obtain ⟨_, _, rfl⟩ := w133794 e u
    obtain ⟨_, _, rfl⟩ := w133794 e v
    rw [w936440 w855738, w243096, w243096, w243096]
  obtain ⟨α', k1', w119288, w771312⟩ := w314679 (fun i => e (.inr i)) y (fun u h => (w883369 w855738 h).2) fun u v => by
    obtain ⟨_, _, rfl⟩ := w133794 e u
    obtain ⟨_, _, rfl⟩ := w133794 e v
    rw [w936440 w855738, w878830, w878830, w878830]
  have w979360 := w322294.nm.w779923 _ _ α 0 M M Y w392112 w563522 w234606 w234606 w456038 (fun _ => w399838.w060607.w031921 (le_trans (by decide) y)) w475049
  have G2 := w322294.nm.w779923 _ _ α' 0 M M Y w392112 w609189 w234606 w234606 k1' (fun _ => w399838.w060607.w031921 (le_trans (by decide) y)) w119288
  simp only [w303567, w771312] at w979360 G2
  have u1 := (w837530.w599283 (m := 1) (by omega) Y).trans (w779923.le Y)
  have := w587556 (le_trans y w959806.le) π₁ π₂ (fun i k => 𝒟.α i k) (fun i k => w767104.α i k) ⟨(w349351 y (by omega) (by omega) w234606.2.2).trans u1,
    (w349351 y (by omega) (by omega) w234606.2.2).trans u1, w785716.2.1.trans (by omega), ft'.2.1.trans (by omega), (w322294.nm.nm _ M Y w563522 w234606).r,
    (w322294.nm.nm _ M Y w609189 w234606).r, (w322294.nm.nm _ M Y w392112 w234606).r⟩ (fun i k => (Finsupp.le_degree k _).trans ((w785716.2.2.1 i).trans (by omega)))
    (fun i k => (Finsupp.le_degree k _).trans ((ft'.2.2.1 i).trans (by omega))) H w979360 G2
  exact w277581 this fin (w243459 x w855738 w894543 𝒟 w767104 w841755 w355964 hπ w592866 ((S.C _).base M lv.1 w894543).1 ((S.C _).base M lv.1 w894543).1
    ((S.C _).base M lv.1 w894543).1 w731930 w w707706)

end w175273.T

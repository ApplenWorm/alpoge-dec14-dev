import P.M42646
import P.M18682

set_option autoImplicit false

noncomputable section
namespace w056784.P
open w810138 w228282 Matrix Complex MvPolynomial
open w299695 (w524132 E w731930 Le)
open w228282.w642562 (w870640 ht w022064 w958879 v019152)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] w299695.E
variable {g r M R : ℕ}

structure w947202 : Prop where
  G : w486896
  l : w326116
  rk : w771037
  w841755 : w701186
  w914363 : w665054
  h0 : v019152
  good : w638137
  alg : ∀ g M, v080436 9 g M → ∀ r 𝔲 (D : v974137 g r M 𝔲), D.w851393
  pair : ∀ g M, v080436 9 g M → ∀ r (𝔮 𝔟 w271382 : Lie (g + r)) w200115 (a a' : w300491 (g + r)), v811615 𝔮 𝔟 w271382 w200115 → w228282.w668408 𝔮 a →
    a' ∈ w228282.v460018 𝔟 a → w228282.w668408 w271382 a' → ∀ 𝔲 (D : v974137 g r M 𝔲) (D₁ : v974137 g r M w200115), v482476 g 𝔲 ≤ 𝔟 → w854883 F.w340002 (D.θ a) (D₁.θ a')

theorem w262448 {R' : ℕ} (h : w863139 g r M R) (l : R ≤ R') : w863139 g r M R' := ⟨h.1.trans l, h.2.trans l⟩
theorem w084988 {𝔲 : Sub r} {D : v974137 g r M 𝔲} {R' : ℕ} (h : w323743 D R) (l : R ≤ R') : w323743 D R' :=
  ⟨w262448 h.1 l, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, le_trans h.2.2.2 (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Int.ofNat_le.2 l), c⟩)⟩
theorem w208754 {k : ℕ} (lv : v080436 k g M) (h : w863139 g r M R) : w524132 R ∧ M ≤ R :=
  ⟨((v080436.w641148 g).E k).mono (lv.le.trans ((w299695.w633640 95 M).trans h.1)), (w299695.w633640 95 M).trans h.1⟩

theorem w873003 (h1 : M ≤ R) (h2 : g + r ≤ R) : Le 4 R (Fintype.card (w247873 g r M)) := by
  have a : Le 0 R r := Le.v570375 (by omega)
  have b : Le 0 R g := Le.v570375 (by omega)
  refine Le.v558824 (b := (r * r + 1) * M ^ (g + g)) ?_ (((a.mul a).add Le.v952775).mono.mul ((Le.v570375 h1).pow (b.add b)))
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)

theorem w677173 (G : w486896) {𝔲 : Sub r} {D : v974137 g r M 𝔲} (al : D.w851393) {μ : ℕ}
    {𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ)} (h : w294455 R 𝒢) {a : Fin μ → ℂ} {σ : ℂ ≃+* ℂ} (s1 : ∀ i, σ (a i) = a i)
    (s2 : σ (w882505 M) = w882505 M) {p p' : w300491 (g + r)} (c : F.v089376 (w982834 g r) D.θ σ p p') (m : p ∈ v996760 (w982834 g r) D.θ 𝒢 a)
    (w887069 : ¬ D.v383889 (v996760 (w982834 g r) D.θ 𝒢 a) p) : D.w293545 (D.v657442 p') = D.w293545 (D.v657442 p) ∧ p' ∈ v996760 (w982834 g r) D.θ 𝒢 a ∧
      ¬ D.v383889 (v996760 (w982834 g r) D.θ 𝒢 a) p' ∧ w022064 (D.θ p') = fun i => σ (w022064 (D.θ p) i) := by
  obtain ⟨w630743, w367541⟩ := ((G.f.w913482 _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.2 σ s2).2 p p' c
  obtain ⟨w030712, w437510⟩ := (w367541 ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
    ((w731071 _ _ h le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s1).v417229 subset_rfl)
  exact ⟨w630743, w030712.1 m, fun k => w887069 (w437510 k), (w175206 c.2.2).trans (funext fun i => (map_div₀ σ _ _).symm)⟩

theorem w857491 {U e : ℕ} {y X : ℝ} (hU : w524132 U) (hX : 2 ≤ X) (w253539 : 0 ≤ y) (h : y ≤ U * X) (he : e ≤ U) :
    y ^ e ≤ (U * X) ^ U := (pow_le_pow_left₀ w253539 h e).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.2 (le_trans (by norm_num) hU)) (by linarith)) he)

theorem w351694 {U : ℕ} (hU : w524132 U) {X x : ℝ} (hX : 2 ≤ X) (h : x ≤ U * (U * X) ^ U) : x ≤ X ^ E 1 U := by
  have u1 : (1 : ℝ) ≤ U := Nat.one_le_cast.2 (le_trans (by norm_num) hU)
  have w : 0 ≤ U * (U * X) ^ U := by positivity
  exact v952775 hU hX (by nlinarith [mul_le_mul_of_nonneg_right u1 w])

def w576900 (g r M s : ℕ) : Prop := ∀ 𝔲 (D : v974137 g r M 𝔲) R, w323743 D R → ∀ μ ≤ R,
  ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), w294455 R 𝒢 → ∀ a (d : ℕ) (t : ℝ), ∀ p ∈ v996760 (w982834 g r) D.θ 𝒢 a, 0 ≤ t →
    w448691 a t → v593690 (Sum.elim a (w022064 (D.θ p))) d → ¬ D.v383889 (v996760 (w982834 g r) D.θ 𝒢 a) p → D.w293545 (D.v657442 p) < s →
    w448691 (w022064 (D.θ p)) ((d + t + 2) ^ E (600 * s) R)

theorem v791119 (H : w947202) (w113447 : w697402) (iso : w007594) (w535350 : w344132) (w365333 : w721227) (w896067 : w157560) (w158018 : w382575) (lv : v080436 9 g M) {s : ℕ}
    (ih : w576900 g r M s) : w576900 g r M (s + 1) := by
  intro 𝔲 D R w104601 μ hμ 𝒢 h𝒢 a d t p hp t0 ha dg w887069 sd
  obtain ⟨w641148, w202300⟩ := w208754 lv w104601.1
  have w694605 := lv.mono (show 6 ≤ 9 by norm_num) le_rfl
  have go := (H.good g M w694605).good
  have al := H.alg g M lv r
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have w468464 : (2 : ℝ) ≤ d + t + 2 := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = E 190 (E 20 (E 350 R)) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = E (600 * s) (E 6 b) := ⟨_, rfl⟩
  have fin : (d + t + 2) ^ E 1 U ≤ (d + t + 2) ^ E (600 * (s + 1)) R := pow_le_pow_right₀ (by linarith) (by
    simp only [hU, hb, w299695.w579519]
    exact w299695.w848451 (by omega) R)
  have l1 : E 20 (E 350 R) ≤ b := (w299695.w633640 190 _).trans_eq hb.symm
  have w702372 : E 350 R ≤ b := (w299695.w633640 _ _).trans l1
  have lR : R ≤ b := (w299695.w633640 _ _).trans w702372
  have w128421 := w641148.mono lR
  have w425992 : ∀ {x}, x ≤ E 6 b → x ≤ U := fun h => (w299695.w718892 _ h).trans_eq hU.symm
  have w091210 : b ≤ U := w425992 (w299695.w633640 _ _)
  have w466077 : (b : ℝ) ≤ U := Nat.cast_le.2 w091210
  have w395157 := w128421.mono w091210
  have w780697 : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) w395157
  rcases w365333 g M (lv.mono (by norm_num) le_rfl) r 𝔲 D R w104601 μ hμ 𝒢 h𝒢 a d (U * t) _ p hp
    (w786984 H.h0 (dg.v376620 le_rfl fun k h i => h (.inl i)) ha t0 (by rw [Fintype.card_fin]; omega)) (w375327 H.h0 dg) w887069 with
    h | ⟨σ, p', 𝔫, s1, s2, w391106, n1, w570428, w074350, w809400, w888237⟩
  · refine fun i => (((w273801 H.h0 h).2.1 (.inr i)).trans (w351694 w395157 w468464 ?_)).trans fin
    exact (w857491 w395157 w468464 (by positivity) (by nlinarith) (w702372.trans w091210)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  obtain ⟨w630743, w367541, w030712, w068608⟩ := w677173 H.G (al 𝔲 D) h𝒢 s1 s2 w391106 hp w887069
  have w102650 : v593690 (Sum.elim a (w022064 (D.θ p'))) d := (dg.map σ).v376620 le_rfl fun k h => by
    rintro (i | i)
    · have : σ (a i) ∈ k := h (.inl i)
      rwa [s1] at this
    · rw [w068608]
      exact h (.inr i)
  obtain ⟨𝔮, 𝔟, w271382, w200115, D₁, γ, w087246, w105579, w358612, w862949, w343697, w330112, w622047⟩ := w896067 g M w694605 r _ (w262448 w104601.1 (w299695.w633640 _ _)) 𝔲 𝔫 p' n1 w570428 w888237
  obtain ⟨q, w, w564880, -⟩ := w862949.ex p' w087246
  obtain ⟨ν, hν, ρ, 𝒬, w578995, w349374, w035095⟩ := w158018 g M lv r _ w343697.1 𝔮 𝔟 w271382 w200115 γ p' w862949 w087246 w330112 w622047
  rw [← hb] at hν w578995 w349374
  obtain ⟨w288486, w468430, -⟩ := w273801 H.h0 w349374
  obtain ⟨w617143, w020316⟩ := v485831 H.h0 (n := 8 * M ^ 2) (by have := lv.1; positivity)
  rw [show ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = w642562.w882505 M by rw [w642562.w882505]; push_cast; rfl] at w617143 w020316
  obtain ⟨m', hm, a', e₁, e₂, e₃, rfl, rfl, w337609, w511153⟩ : ∃ m' ≤ μ + ν + 1, ∃ (a' : Fin m' → ℂ) (e₁ : Fin μ → Fin m')
      (e₂ : Fin ν → Fin m') (e₃ : Fin m'), a = a' ∘ e₁ ∧ ρ = a' ∘ e₂ ∧ a' e₃ = w642562.w882505 M ∧ ∀ P : ℂ → Prop,
        (∀ i, P (a i)) → (∀ i, P (ρ i)) → P (w642562.w882505 M) → ∀ i, P (a' i) :=
    ⟨_, le_rfl, Fin.cons (w642562.w882505 M) (Fin.append a ρ), fun i => (Fin.castAdd ν i).succ, fun i => (Fin.natAdd μ i).succ, 0,
      funext fun i => by simp, funext fun i => by simp, rfl, fun P h1 h2 h3 i => Fin.cases h3 (fun i =>
        Fin.addCases (fun i => by simpa using h1 i) (fun i => by simpa using h2 i) i) i⟩
  have off := (H.w841755 g r M _ _ go).off
  obtain ⟨c, hc⟩ := (off p' w087246.1).2 none
  obtain ⟨c', hc'⟩ := (off q w564880.1).2 none
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (D.v164908 w087246.1)
  obtain ⟨i', hi'⟩ := Function.ne_iff.1 (D₁.v164908 w564880.1)
  have nb : w228282.w496948 𝔟 p' := (((H.l.w556812 g r).2.2 p' w087246.1).2.2.2.1 𝔟 fun A h => w087246.2.1 A (w862949.le.1 h)).2
    ((w087246.w731507 H.l).trans w862949.le.2.1)
  have full := w875499 H.l nb ((((H.l.w556812 g r).2.2 p' w087246.1).2.2.2.2.2 𝔲 D.symm).1.w831843 H.l) (w358612.subset.trans w074350)
  have pos := (w875499 H.l n1 nb w358612.superset).trans (w177861 inf_le_right p')
  have w533252 : Le 0 b b := Le.v570375 le_rfl
  have f1 := w084988 w104601 lR
  have f2 := w084988 w343697 l1
  have w810668 : 4 * b ≤ E 1 b := w299695.w938564 w128421 (Le.mul Le.v952775 w533252).mono
  have w378627 : 65536 ≤ b := w128421
  have n0 := f1.2.1
  have w894717 := f2.2.1
  have w349351 : Fintype.card (w247873 g r M ⊕ w247873 g r M) + b ≤ E 1 b := by
    have k := w873003 (w202300.trans lR) f1.1.2
    rw [Fintype.card_sum]
    exact w299695.w938564 w128421 ((k.add k).add (Le.v570375 le_rfl)).mono
  let S : w342987 g r M (E 1 b) :=
    { 𝔲 := 𝔲, w200115 := w200115, D := D, D₁ := D₁, 𝔮 := 𝔮, 𝔟 := 𝔟, w271382 := w271382, p := p', q := q, m := μ, n := ν, m' := m', b := b
      𝒢 := 𝒢, 𝒬 := 𝒬, a := a', e₁ := e₁, e₂ := e₂, e₃ := e₃, c := (none, c), c' := (none, c'), i := i, i' := i'
      G := H.G, l := H.l, rk := H.rk
      eq := fun c₀ => (w535350 g M w694605 r R w104601.1 c₀).imp fun _ h => ⟨fun f hf =>
        have : E 9 R ≤ E 1 b := w299695.w718892 1 ((w299695.w848451 (by norm_num) R).trans w702372)
        ⟨w095371 (h.1 f hf).1 this this, (h.1 f hf).2⟩, h.2⟩
      off := off
      al := ⟨al _ _, al _ _⟩
      w627172 := fun T h => ⟨(((H.w914363 g r M _ _ go 𝔲 D).2.1 F.w340002).2.2 T h).2.2.1 inferInstance,
        (((H.w914363 g r M _ _ go w200115 D₁).2.1 F.w340002).2.2 T h).2.2.1 inferInstance⟩
      w628036 := fun T T' x y z => H.pair g M lv r _ _ _ _ T T' w862949 x y z 𝔲 D D₁ w105579
      dg := ⟨fun j => by have := f1.2.2.1 j; omega, fun j => by have := f2.2.2.1 j; omega⟩
      sl := w862949, hu := w105579, hp := w087246, hq := w564880, w837989 := w, full := full, hb := by omega
      h𝒢 := fun P h => ⟨w095371 (h𝒢 P h).1 lR lR, (h𝒢 P h).2⟩
      w384668 := w578995, pair := w035095
      alg := w511153 (· ∈ F.w340002) (fun j => dg.v784864 (.inl j)) w288486.v784864 (w617143.v784864 ())
      w882505 := w337609, mem := w367541, w887069 := w030712, ne := ⟨hc, hc', hi, hi'⟩ }
  have w595790 := w128421.E 1
  have c1 : Fintype.card (Fin m' ⊕ Fin D.n) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have c2 : Fintype.card (Fin m' ⊕ Fin D₁.n) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have w915672 : ∀ n ≤ b, Fintype.card ((w247873 g r M ⊕ w247873 g r M) ⊕ Fin n) ≤ E 1 b := fun n h => by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have D1 : v593690 (Sum.elim a' S.y) (d * b * (8 * M ^ 2)) := ((w102650.elim w288486).elim w617143).v376620 le_rfl fun k h => by
    rintro (j | j)
    exacts [w511153 (· ∈ k) (fun j => h (.inl (.inl (.inl j)))) (fun j => h (.inl (.inr j))) (h (.inr ())) j,
      h (.inl (.inl (.inr (j, i))))]
  have w574061 : E 4 (E 1 b) = E 5 b := w299695.w579519 4 1 b
  have D2 : v593690 (Sum.elim a' S.y') (U * d) := (w273801 H.h0 (iso _ _ _ _ w595790 c1 (w915672 _ w894717)
    (by rw [Fintype.card_fin]; omega) (Sum.elim a' S.y) (Sum.elim (Sum.elim S.x S.x') S.y') Sum.inr _ _ (w375327 H.h0 D1)
    fun I hI w220534 j => S.w029459 (fun j => D1.v784864 (.inr j)) hI w220534 j)).1.v376620 (by
      have : E 5 b * (b * (8 * M ^ 2)) ≤ U := w425992 (w299695.v791119 w128421 (Le.mono (j := 5) (Le.mul (Le.v570375 le_rfl)
        (Le.mul (Le.v570375 (w299695.w633640 5 b)) (Le.mul Le.v952775 (Le.pow (Le.v570375 (w299695.w718892 5 (w202300.trans lR))) Le.v952775))))))
      rw [w574061]
      exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right d this)) fun k h => by
    rintro (j | j)
    exacts [h (.inl (.inl j)), h (.inr j)]
  have H1 : w448691 a' (t + U) := w511153 (v674267 · ≤ t + U) (fun j => (ha j).trans (by linarith))
    (fun j => (w468430 j).trans (by linarith)) (by rw [w020316]; linarith)
  have H2 := ih w200115 D₁ (E 3 (E 1 b)) (w084988 f2 (w299695.w718892 3 (w299695.w633640 1 b))) m' (w299695.w718892 3 (by omega)) (S.v919740 _)
    (fun _ h => h.1) a' (U * d) (t + U) q ⟨w564880.1, fun _ h => h.2⟩ (by linarith) H1 (D2.v376620 le_rfl fun k h => by
      rintro (j | j)
      · exact h (.inl j)
      · exact (congrFun (w175206 (w849590 hi')) j).subst (motive := (· ∈ k)) (div_mem (h (.inr j.1)) (h (.inr j.2))))
    (S.lift w113447 w595790 c2 (w915672 _ n0)) (by
      have m1 := (H.l.w536013 g r _ _ _ _ _ _ _ w862949 w105579 w087246 w w564880).1
      have w066881 := v974137.w090634 H.l (al 𝔲 D) w087246.1
      have w894543 := v974137.w090634 H.l (al w200115 D₁) w564880.1
      omega)
  have w478572 : w448691 (Sum.elim a' S.y') ((U * (d + t + 2)) ^ U) := by
    rintro (j | j)
    · exact (H1 j).trans (le_trans (pow_one _).ge (w857491 w395157 w468464 (by linarith) (by nlinarith) (by omega)))
    · refine (H2 (j, i')).trans (w857491 w395157 w468464 (by positivity) (by push_cast; nlinarith) ?_)
      rw [hU, w299695.w579519 3]
      exact w299695.w689939 _ (w299695.w848451 (by norm_num) b)
  obtain ⟨w971503, w643057, -⟩ := w273801 H.h0 (iso _ _ _ _ w595790 c2 (w915672 _ n0) (by rw [Fintype.card_fin]; omega)
    (Sum.elim a' S.y') (Sum.elim (Sum.elim S.x S.x') S.y) Sum.inr _ _
    (w786984 H.h0 D2 w478572 (by positivity) (w425992 (w299695.up c2))) fun I hI w220534 j => S.w178382 hI w220534 j)
  have w101995 := w764603 H.h0 (x := S.y) (w971503.v376620 le_rfl fun k h j => h (.inr j)) fun j => w643057 (.inr j)
  rw [show w022064 S.y = _ from (w175206 (w849590 hi)).trans w068608, w574061] at w101995
  have w727708 : ((E 5 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (w425992 (w299695.up le_rfl))
  exact fun j => ((w085725 H.h0 σ _).ge.trans (v952775 w395157 w468464 ((w101995 j).trans (by gcongr)))).trans fin

end w056784.P

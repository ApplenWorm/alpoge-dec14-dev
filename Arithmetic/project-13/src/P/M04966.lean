import P.M27795
import P.M84070

noncomputable section
namespace w439130.w078010
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V w439130.w966260.v542217
open w439130.V.v801307 (specialize w807485 v810589 v834387 w604323)
open w439130.V.v801307.w914032 (w243271 w519453 w830735 w117167 w282860)
open w439130.V.w618655 (v992012)
open w357961.w080701 (w702044)
open Fintype (card)
open w439130.w906888

private lemma w766438 {g n k c k' : ℕ} (hn : n ≤ g) (hk : k ≤ g) (hc : c ≤ g)
    (hk' : (g + 2) ^ 20 ≤ k') :
    g + n * k + (1 + c * g) ≤ (g + 2) ^ 3 ∧ 2 + n * k ≤ (g + 2) ^ 3 ∧
      2 * (g + 2) ^ 3 + 2 * (g + 2) ^ 8 ≤ (g + 2) ^ 12 ∧ (g + 2) ^ 3 ≤ k' ∧ n * k + 2 ≤ k' := by
  have hnk : n * k ≤ g * g := Nat.mul_le_mul hn hk
  have hcg : c * g ≤ g * g := Nat.mul_le_mul_right _ hc
  have h3 : (g + 2) ^ 3 = g * g * g + 6 * (g * g) + 12 * g + 8 := by ring
  have w959454 : (g + 2) ^ 3 ≤ (g + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w306891 : 16 ≤ (g + 2) ^ 4 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 4)
  have w739633 : (g + 2) ^ 3 ≤ k' := le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) hk'
  refine ⟨by omega, by omega, ?_, w739633, by omega⟩
  calc 2 * (g + 2) ^ 3 + 2 * (g + 2) ^ 8 ≤ 16 * (g + 2) ^ 8 := by omega
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 8 := Nat.mul_le_mul_right _ w306891
    _ = (g + 2) ^ 12 := by ring

private lemma w209819 {φ S : Type} [Fintype φ] [DecidableEq φ] [CommRing S] {A : ℕ}
    {q d e M U mu cof x0 den w391661 w634623 w339329 : S} {y g n0 n1 b v ρ π : φ → S}
    (hde : d * e = 1) (hvb : ∀ f, v f * b f = 1) (w074646 : den * w391661 = 1)
    (hq : ∀ f, q = e * b f * ρ f + π f)
    (w759487 : den * ∏ f, b f =
      cof * x0 ^ A * M * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f')
    (hM : M * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f' =
      U * (∑ f, g f * n0 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f' +
        mu * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f'))
    (hP : w634623 = M * ∑ f, y f * n1 f ^ A * ρ f)
    (hQ : w339329 = ∑ f, g f * n0 f ^ A * ρ f + mu * ∑ f, y f * n1 f ^ A * ρ f) :
    q = w634623 * (cof * x0 ^ A * w391661) + ∑ f, π f * (cof * x0 ^ A * w391661 * M * y f * n1 f ^ A * d * v f) ∧
      w634623 - U * w339329 =
        -∑ f, π f * (d * v f * (M * y f * n1 f ^ A - U * g f * n0 f ^ A - U * mu * y f * n1
            f ^ A)) := by
  have hρ : ∀ f, ρ f = d * v f * (q - π f) := fun f => by
    linear_combination (-(d * v f)) * hq f - ρ f * (v f * b f) * hde - ρ f * hvb f
  have hV : ∀ a : φ → S, (∑ f, a f * ∏ f' ∈ Finset.univ.erase f, b f') * ∏ f, v f = ∑ f,
      a f * v f := by
    intro a
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h1 : (∏ f' ∈ Finset.univ.erase f, b f') * ∏ f' ∈ Finset.univ.erase f, v f' = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun f' _ => by rw [mul_comm]; exact hvb f'
    rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ f)]
    linear_combination (a f * v f) * h1
  have w648258 : (∏ f, b f) * ∏ f, v f = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun f _ => by rw [mul_comm]; exact hvb f
  have h2 := hV fun f => y f * n1 f ^ A * d
  have h3 := hV fun f => g f * n0 f ^ A * d
  simp only [mul_assoc] at h2 h3
  have hs : ∀ a : φ → S, ∑ f, a f * ρ f = q * ∑ f, a f * (d * v f) - ∑ f,
      π f * (a f * (d * v f)) := by
    intro a
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [hρ f]; ring
  have hsy := hs fun f => y f * n1 f ^ A
  have hsg := hs fun f => g f * n0 f ^ A
  have w237831 : ∑ f, π f * (cof * x0 ^ A * w391661 * M * y f * n1 f ^ A * d * v f) =
      cof * x0 ^ A * w391661 * M * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
  have w790510 : ∑ f, π f * (d * v f * (M * y f * n1 f ^ A - U * g f * n0 f ^ A - U * mu * y f * n1
      f ^ A)) =
      M * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) - U * ∑ f, π f * (g f * n0 f ^ A * (d * v f)) -
        U * mu * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [w237831, w790510]
  simp only [mul_assoc] at hsy hsg w759487 hM hP hQ h2 h3 ⊢
  constructor
  · linear_combination (-(cof * (x0 ^ A * w391661))) * hP - cof * (x0 ^ A * (w391661 * M)) * hsy +
      q * (cof * (x0 ^ A * (w391661 * M))) * h2 + q * w391661 * (∏ f, v f) * w759487 -
      q * (∏ f, b f) * (∏ f, v f) * w074646 - q * w648258
  · linear_combination hP + M * hsy - U * hQ - U * hsg - U * mu * hsy +
      q * (-M * h2 + U * h3 + U * mu * h2 + (∏ f, v f) * hM)

section w223354
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {η S : Type} [CommRing S] [Algebra (w702044 p) S] [CharP S p]
  (y : η → WittVector p S)

private lemma w727618 (hn : 0 < n) {c : ℝ} {w : WittVector p S}
    (hw : v748001.w130144 p (w702044 p) n y c w) :
    w243271 p n S w ∈ v748001.w714333 p (w702044 p) n y c := by
  have h := v748001.w115614 p (w702044 p) n y (hw 0 hn) (p ^ (n - 1))
  rw [w519453]
  convert h using 2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel, zero_add, pow_one]
  push_cast
  field_simp
  ring

private lemma w174775 (w : WittVector p (w702044 p)) :
    w243271 p n S (WittVector.map (algebraMap (w702044 p) S) w) ∈ v748001.w714333 p (w702044 p) n y 0 := by
  rw [w519453, WittVector.map_coeff, ← map_pow]
  exact v748001.w386298 p (w702044 p) n y _

omit [Algebra (w702044 p) S] in
private lemma w390960 {γ σ : Type} (c : γ → WittVector p S) (z : σ → WittVector p S)
    (F : MvPolynomial (γ ⊕ σ) ℤ) :
    w243271 p n S (w021680 c z F) = eval₂ (Int.castRingHom S)
        (fun a => w243271 p n S (Sum.elim c z a)) F := by
  rw [w021680, ← RingHom.comp_apply, comp_eval₂Hom, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

omit [CharP S p] in
private lemma w428118 {σ : Type} (v : σ → S) (w573381 : ∀ a, v a ∈ v748001.w714333 p (w702044 p) n y 1)
    (F : MvPolynomial σ ℤ) {g : ℕ} (hF : F.totalDegree ≤ g) :
    eval₂ (Int.castRingHom S) v F ∈ v748001.w714333 p (w702044 p) n y g := by
  have h : eval₂ (Int.castRingHom S) v F = aeval v (map (Int.castRingHom (w702044 p)) F) := by
    rw [aeval_def, eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  rw [h]
  refine v748001.w421733 p (w702044 p) n y v (fun _ => 1) w573381 _ fun d hd => ?_
  have w795580 : d.degree ≤ g := (le_totalDegree (support_map_subset _ _ hd)).trans hF
  have hw : Finsupp.weight (fun _ : σ => (1 : ℝ)) d = (d.degree : ℝ) := by
    rw [Finsupp.degree_eq_weight_one]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact_mod_cast w795580

omit [CharP S p] in
private lemma w373918 {α : Type} (s : Finset α) (f : α → S) {c : ℝ}
    (h : ∀ a ∈ s, f a ∈ v748001.w714333 p (w702044 p) n y c) :
    ∏ a ∈ s, f a ∈ v748001.w714333 p (w702044 p) n y (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v748001.w732725 p (w702044 p) n y
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    convert v748001.w346921 p (w702044 p) n y (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)) using 2
    push_cast
    ring

end w223354

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]

theorem w377775 (w773021 : v621234.w309416) (𝒜 : w712604 γ ι ζ φ μ κ) (n k g : ℕ)
    (den cof : μ → _) (num : μ → _) (hn : 0 < n)
    (hP : ∀ j, w807485 (𝒜.v738330 j) (n * k) 0 (den j) (cof j) (num j))
    (hg : n + k + card φ + card μ ≤ g)
    (hb : ∀ j, v992012 g (den j) ∧ v992012 g (cof j) ∧ ∀ l, v992012 g (num j l))
    (p : ℕ) [Fact p.Prime] (c' : Option γ → v608917 p) (c : γ → v608917 p)
    (hc : ∀ a, c' (some a) = c' none * c a)
    (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × v834387 ζ φ → ℝ) (s s' : μ → ℝ)
    (hτ : ∀ j, 0 ≤ s j ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s j ∧
      τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' j ∧ ∀ i, τ (.inr (j, some (f, true, i))) ≤ s j)
    (k' : ℕ) (hk' : (g + 2) ^ 20 ≤ k')
    (S : Type) [Field S] [Algebra (w702044 p) S] [CharP S p]
    (x : w300491 p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × v834387 ζ φ) S) (E : WittVector p S)
    (hE : w092630 p (w702044 p) (x ∘ .inl) (specialize c' (∏ j, rename (v710062 j) (den j))) * E = 1)
    (hnum : ∀ l, x (.inr l) = E * w092630 p (w702044 p) (x ∘ .inl)
      (specialize c' (rename (v710062 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1,
          rename (v710062 j) (den j))))
    (t : ι → WittVector p S) (w873567 : WittVector p S)
    (hX : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l)
    (w193190 : w021680 (fun a => WittVector.map (algebraMap (w702044 p) S) (c a)) t 𝒜.D * w873567 = 1)
    (hDs : v748001.w130144 p (w702044 p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
        o.elim E (x ∘ .inl)) (((g + 2) ^ 8 : ℕ) : ℝ)
      (w021680 (fun a => WittVector.map (algebraMap (w702044 p) S) (c a)) t 𝒜.D))
    (w004160 : ∀ j f, ∃ v ∈ v748001.w714333 p (w702044 p) n (fun o :
        Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) => o.elim E (x ∘ .inl)) (((g + 2) ^ 8 : ℕ) : ℝ),
      v * (w021680 (fun a => WittVector.map (algebraMap (w702044 p) S) (c a)) t (𝒜.β j f)).coeff
          0 ^ p ^ (n - 1) = 1)
    (j : μ) (q : S) (w531483 : Submodule (w702044 p) S)
    (hq : ∀ f, q ∈ Submodule.span (w702044 p)
        {(w873567 * w021680 (fun a => WittVector.map (algebraMap (w702044 p) S) (c a)) t (𝒜.β j f)).coeff
            0 ^ p ^ (n - 1)} *
        v748001.w714333 p (w702044 p) n
          (fun i => w873567 * w021680 (fun a => WittVector.map (algebraMap (w702044 p) S) (c a)) t (𝒜.z j f i))
              k ⊔ w531483) :
    ∃ P R : w007973 (w702044 p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × v834387 ζ φ),
      P ∈ w271546 p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' j + (n * k : ℕ) * s j) ∧
          P ∈ w271546 p _ _ 1 k' ∧
      R ∈ w271546 p _ _ 1 k' ∧
      q ∈ Submodule.span (w702044 p) {ev (w702044 p) _ x P} * v748001.w714333 p (w702044 p) n
          (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) => o.elim E (x ∘ .inl)) k' ⊔
        w531483 * v748001.w714333 p (w702044 p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
            o.elim E (x ∘ .inl)) (((g + 2) ^ 12 : ℕ) : ℝ) ∧
      ev (w702044 p) _ x (P - w397321 p (w702044 p) n (.inr (j, .inr 0)) * R) ∈
        w531483 * v748001.w714333 p (w702044 p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
            o.elim E (x ∘ .inl)) (((g + 2) ^ 12 : ℕ) : ℝ) := by
  classical
  have w234599 : ∀ a, WittVector.map (algebraMap (w702044 p) S) (c' (some a)) =
      WittVector.map (algebraMap (w702044 p) S) (c' none) * WittVector.map (algebraMap (w702044 p) S) (c a) :=
    fun a => by rw [hc a, map_mul]
  let cS : Option γ → WittVector p S := fun a => WittVector.map (algebraMap (w702044 p) S) (c' a)
  let cc : γ → WittVector p S := fun a => WittVector.map (algebraMap (w702044 p) S) (c a)
  let w269815 : μ → v810589 ι φ → WittVector p S := fun i w => x (.inl (Sum.map id (fun w => (i, w)) w))
  have hspec : ∀ i (F : MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ),
      w092630 p (w702044 p) (x ∘ .inl) (specialize c' (rename (v710062 i) F)) = w021680 cS (w269815 i) F := by
    intro i F
    rw [w830735]
    change eval₂ _ _ (rename _ F) = eval₂ _ _ F
    rw [eval₂_rename]
    congr 1
    funext w
    rcases w with a | o | w <;> rfl
  have w217862 : ∀ (s : Finset μ)
      (F : μ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ),
      specialize c' (∏ i ∈ s, F i) = ∏ i ∈ s, specialize c' (F i) := fun s F =>
    map_prod (aeval (R := ℤ) (Sum.elim (fun g => C (c' g)) X)) F s
  have w387345 : ∀ F G : MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ,
      specialize c' (F * G) = specialize c' F * specialize c' G := fun F G =>
    map_mul (aeval (R := ℤ) (Sum.elim (fun g => C (c' g)) X)) F G
  have w728137 : (∏ i, w021680 cS (w269815 i) (den i)) * E = 1 := by
    simpa only [w217862, map_prod, hspec] using hE
  set w391661 := E * ∏ i ∈ Finset.univ.erase j, w021680 cS (w269815 i) (den i) with w279690
  have w074646 : w021680 cS (w269815 j) (den j) * w391661 = 1 := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w021680 cS (w269815 i) (den i))
      (Finset.mem_univ j)] at w728137
    linear_combination w728137
  have hw : ∀ l, x (.inr (j, l)) = w391661 * w021680 cS (w269815 j) (num j l) := fun l => by
    rw [hnum (j, l)]
    simp only [w387345, w217862, map_mul, map_prod, hspec]
    ring
  have hden : IsUnit (w021680 cS (w269815 j) (den j)) := IsUnit.of_mul_eq_one _ w074646
  have w594804 : ∀ l, w021680 cS (w269815 j) (den j) * x (.inr (j, l)) = w021680 cS (w269815 j) (num j l) :=
      fun l => by
    rw [hw l]
    linear_combination w021680 cS (w269815 j) (num j l) * w074646
  obtain ⟨-, w759487, w317217⟩ := (hP j (WittVector p S) cS (w269815 j)).2 cc t 0 w234599 (fun l => hX l)
    (by simp [w712604.v738330, w930919])
  obtain ⟨hz, hM⟩ := (w317217 hden (fun l => x (.inr (j, l)))).1 w594804
  simp only [w712604.v738330, w930919, Polynomial.eval₂_C, pow_zero, mul_one] at w759487 hz hM
  have hR : ∀ f, ∃ w358701 ∈ w271546 p (fun _ : ζ => n) (w702044 p) 1 k, ∃ w323966 ∈ w531483,
      q = w243271 p n S (w873567 * w021680 cc t (𝒜.β j f)) *
        ev (w702044 p) _ (fun i => w873567 * w021680 cc t (𝒜.z j f i)) w358701 + w323966 := by
    intro f
    obtain ⟨a, ha, w323966, w119866, rfl⟩ := Submodule.mem_sup.1 (hq f)
    obtain ⟨z, ⟨w358701, w897961, rfl⟩, rfl⟩ := Submodule.mem_span_singleton_mul.1 ha
    exact ⟨w358701, w897961, w323966, w119866, rfl⟩
  choose R w937202 π hπ w255358 using hR
  obtain ⟨P, Q, w261715, hP1, w146387, w107972⟩ := w961095 w773021 p n k hn j R w937202 τ (s j) (s' j) (hτ j)
  have w512847 : ∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
      x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * (w873567 * w021680 cc t (𝒜.z j f i)) := by
    intro f b i
    have h1 : w021680 cc t 𝒜.D * x (.inr (j, some (f, b, i))) =
        x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * w021680 cc t (𝒜.z j f i) := hz f b i
    linear_combination w873567 * h1 - x (.inr (j, some (f, b, i))) * w193190
  obtain ⟨w940719, w734758⟩ := w107972 S x (fun f i => w873567 * w021680 cc t (𝒜.z j f i)) w512847
  choose v w573381 hvb using w004160 j
  have w917417 : ∀ w : WittVector p S, w621889 p n w = w243271 p n S w := fun _ => rfl
  simp only [w917417] at w940719 w734758
  have w303391 := congrArg (w243271 p n S) w759487
  have hM' := congrArg (w243271 p n S) hM
  simp only [w604323, map_mul, map_pow, map_prod, map_sum, map_add] at w303391 hM'
  simp only [v810589.v796865, ite_true, ite_false, Bool.false_eq_true] at w303391 hM'
  have hde : w243271 p n S (w021680 cc t 𝒜.D) * w243271 p n S w873567 = 1 := by rw [← map_mul, w193190, map_one]
  have w980822 : w243271 p n S (w021680 cS (w269815 j) (den j)) * w243271 p n S w391661 = 1 := by
    rw [← map_mul, w074646, map_one]
  obtain ⟨w593734, w362322⟩ := w209819 (A := n * k) (q := q) (d := w243271 p n S (w021680 cc t 𝒜.D))
    (e := w243271 p n S w873567) (M := w243271 p n S (x (.inl (.inr (j, .inr 1)))))
    (U := w243271 p n S (x (.inl (.inr (j, .inr 0))))) (mu := w243271 p n S (x (.inr (j, none))))
    (cof := w243271 p n S (w021680 cS (w269815 j) (cof j))) (x0 := w243271 p n S (x (.inl (.inl none))))
    (den := w243271 p n S (w021680 cS (w269815 j) (den j))) (w391661 := w243271 p n S w391661)
    (w634623 := ev (w702044 p) _ x P) (w339329 := ev (w702044 p) _ x Q)
    (y := fun f => w243271 p n S (x (.inl (.inr (j, .inl (f, 2))))))
    (g := fun f => w243271 p n S (x (.inl (.inr (j, .inl (f, 3))))))
    (n0 := fun f => w243271 p n S (x (.inl (.inr (j, .inl (f, 0))))))
    (n1 := fun f => w243271 p n S (x (.inl (.inr (j, .inl (f, 1))))))
    (b := fun f => w243271 p n S (w021680 cc t (𝒜.β j f))) (v := v)
    (ρ := fun f => ev (w702044 p) _ (fun i => w873567 * w021680 cc t (𝒜.z j f i)) (R f)) (π := π)
    hde hvb w980822 (fun f => by rw [w255358 f, map_mul]) w303391 hM' w940719 w734758
  set y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  have hgen : ∀ l, w243271 p n S (x (.inl l)) ∈ v748001.w714333 p (w702044 p) n y 1 := fun l =>
    w727618 y hn (v748001.w870894 p (w702044 p) n y (some l))
  have w090448 : w243271 p n S E ∈ v748001.w714333 p (w702044 p) n y 1 :=
    w727618 y hn (v748001.w870894 p (w702044 p) n y none)
  have w724196 : ∀ i (F : MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ), F.totalDegree ≤ g →
      w243271 p n S (w021680 cS (w269815 i) F) ∈ v748001.w714333 p (w702044 p) n y g := by
    intro i F hF
    rw [w390960]
    refine w428118 y _ (fun a => ?_) F hF
    rcases a with a | w
    · exact v748001.w251555 p (w702044 p) n y zero_le_one (w174775 y (c' a))
    · exact hgen _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hμ : ((Finset.univ.erase j).card : ℝ) ≤ card μ := by exact_mod_cast Finset.card_le_univ _
  have w386467 : w243271 p n S w391661 ∈ v748001.w714333 p (w702044 p) n y (1 + card μ * g) := by
    rw [w279690, map_mul, map_prod]
    refine v748001.w251555 p (w702044 p) n y ?_ (v748001.w346921 p (w702044 p) n y w090448
      (w373918 y _ _ fun i _ => w724196 i _ (hb i).1.1))
    have := mul_le_mul_of_nonneg_right hμ hg0
    linarith
  obtain ⟨hT, w944431, h12, w739633, w053627⟩ := 
    w766438 (g := g) (n := n) (k := k) (c := card μ) (by omega) (by omega) (by omega) hk'
  have w294984 : (g : ℝ) + ((n * k : ℕ) : ℝ) + (1 + card μ * g) ≤ ((g + 2) ^ 3 : ℕ) := by
    exact_mod_cast hT
  have w072072 : (2 : ℝ) + ((n * k : ℕ) : ℝ) ≤ ((g + 2) ^ 3 : ℕ) := by exact_mod_cast w944431
  have w968166 : 2 * (((g + 2) ^ 3 : ℕ) : ℝ) + 2 * (((g + 2) ^ 8 : ℕ) : ℝ) ≤ ((g + 2) ^ 12 : ℕ) := by
    exact_mod_cast h12
  have w485580 : (((g + 2) ^ 3 : ℕ) : ℝ) ≤ k' := by exact_mod_cast w739633
  have rk : ((n * k + 2 : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast w053627
  have w615167 : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have mono := v748001.w251555 p (w702044 p) n y
  have mul := fun {a b : ℝ} {u w : S} (hu : u ∈ v748001.w714333 p (w702044 p) n y a)
    (hw : w ∈ v748001.w714333 p (w702044 p) n y b) => v748001.w346921 p (w702044 p) n y hu hw
  have w462571 := fun (l : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
    v748001.w115614 p (w702044 p) n y (hgen l) (n * k)
  have hd : w243271 p n S (w021680 cc t 𝒜.D) ∈ v748001.w714333 p (w702044 p) n y ((g + 2) ^ 8 : ℕ) :=
    w727618 y hn hDs
  have ho : w243271 p n S (w021680 cS (w269815 j) (cof j)) * w243271 p n S
      (x (.inl (.inl none))) ^ (n * k) *
      w243271 p n S w391661 ∈ v748001.w714333 p (w702044 p) n y ((g + 2) ^ 3 : ℕ) :=
    mono (by linarith) (mul (mul (w724196 j _ (hb j).2.1.1) (w462571 _)) w386467)
  have w952903 : w243271 p n S (x (.inr (j, none))) ∈ v748001.w714333 p (w702044 p) n y ((g + 2) ^ 3 : ℕ) := by
    rw [hw, map_mul]
    exact mono (by linarith) (mul w386467 (w724196 j _ ((hb j).2.2 none).1))
  have w740289 : ∀ a b c : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2), w243271 p n S (x (.inl a)) *
      w243271 p n S (x (.inl b)) * w243271 p n S (x (.inl c)) ^ (n * k) ∈
        v748001.w714333 p (w702044 p) n y ((g + 2) ^ 3 : ℕ) := fun a b c =>
    mono (by linarith) (mul (mul (hgen a) (hgen b)) (w462571 c))
  have hxb : ev (w702044 p) _ x (w397321 p (w702044 p) n (.inr (j, .inr 0))) =
      w243271 p n S (x (.inl (.inr (j, .inr 0)))) :=
    w117167 hn x _
  refine ⟨P, Q, w261715, w282860 hP1 rk, w282860 w146387 rk, ?_, ?_⟩
  · rw [w593734]
    refine add_mem (Submodule.mem_sup_left
        (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
      (mono w485580 ho))) (Submodule.mem_sup_right (Submodule.sum_mem _ fun f _ =>
        Submodule.mul_mem_mul (hπ f) ?_))
    have h1 := mul (mul (mul ho (w740289 (.inr (j, .inr 1)) (.inr (j, .inl (f, 2)))
        (.inr (j, .inl (f, 1)))))
      hd) (w573381 f)
    simp only [mul_assoc] at h1 ⊢
    exact mono (by linarith) h1
  · rw [map_sub, map_mul, hxb, w362322]
    refine neg_mem (Submodule.sum_mem _ fun f _ => Submodule.mul_mem_mul (hπ f) ?_)
    have h2 := w740289 (.inr (j, .inr 1)) (.inr (j, .inl (f, 2))) (.inr (j, .inl (f, 1)))
    have h3 := w740289 (.inr (j, .inr 0)) (.inr (j, .inl (f, 3))) (.inr (j, .inl (f, 0)))
    have h4 := mul (mul (mul (hgen (.inr (j, .inr 0))) w952903) (hgen (.inr (j, .inl (f, 2)))))
      (w462571 (.inr (j, .inl (f, 1))))
    have h5 : w243271 p n S (x (.inl (.inr (j, .inr 1)))) * w243271 p n S
        (x (.inl (.inr (j, .inl (f, 2))))) *
        w243271 p n S (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) -
        w243271 p n S (x (.inl (.inr (j, .inr 0)))) * w243271 p n S
            (x (.inl (.inr (j, .inl (f, 3))))) *
          w243271 p n S (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) -
        w243271 p n S (x (.inl (.inr (j, .inr 0)))) * w243271 p n S (x (.inr (j, none))) *
          w243271 p n S (x (.inl (.inr (j, .inl (f, 2))))) * w243271 p n S
              (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) ∈
        v748001.w714333 p (w702044 p) n y (2 * ((g + 2) ^ 3 : ℕ)) :=
      sub_mem (sub_mem (mono (by linarith) h2) (mono (by linarith) h3)) (mono (by linarith) h4)
    exact mono (by linarith) (mul (mul hd (w573381 f)) h5)

end w439130.w078010

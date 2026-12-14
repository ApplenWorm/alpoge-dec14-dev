import P.M05012
import P.M63321
import P.M61139
import P.M38499
import P.M92587

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial w439130

section sub
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem w166390 {a b : ℝ} (h : a ≤ b) : w271546 p dep K 1 a ≤ w271546 p dep K 1 b :=
  fun _ hQ => w606670.2 fun c hc => (w606670.1 hQ c hc).trans h

private theorem w514702 (a b : ℝ) : w271546 p dep K 1 a * w271546 p dep K 1 b ≤
    w271546 p dep K 1 (a + b) :=
  Submodule.mul_le.2 fun _ hx _ hy => w294710 hx hy

private theorem w689039 (v : v129527 K dep) (J : Submodule K (v129527 K dep)) {D D' : ℝ}
    (h : D ≤ D') :
    Submodule.span K {v} * w271546 p dep K 1 D ⊔ J * w271546 p dep K 1 D ≤
      Submodule.span K {v} * w271546 p dep K 1 D' ⊔ J * w271546 p dep K 1 D' :=
  sup_le_sup (mul_le_mul' le_rfl (w166390 p h)) (mul_le_mul' le_rfl (w166390 p h))

private theorem w013754 (m : ℕ) (l : ι) :
    w199037 p (fun _ : ι => m + 1) K (X l) = X (w299630 m l) ^ p ^ m := by
  rw [w199037, aeval_X, Nat.add_sub_cancel]
  congr 1

private theorem w786542 (m : ℕ) (l : ι) :
    w199037 p (fun _ : ι => m + 1) K (X l) ∈ w271546 p _ K 1 1 := by
  rw [w013754, X_pow_eq_monomial, w606670]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), w268840]
end sub

section num
private theorem w650006 (N q d t : ℕ) :
    (w362988 N q t + 1) * (w658495 N q d t + 1) + (w016952 N q t + 1) * w757562 N q d
             t * (1 + w016952 N q t * w492922 N q t) +
      w757562 N q d t ≤ w857090 N q d t := by
  unfold w857090
  have hr : w362988 N q t + 1 ≤ w757562 N q d t := by
    unfold w757562
    nlinarith [Nat.zero_le ((4 * w401937 N q t + 3) * (w401937 N q t + 1) * (w362988 N q t + 1)),
        Nat.zero_le (w401937 N q t)]
  set T := w757562 N q d t
  set w398810 := w658495 N q d t
  set w648733 := w492922 N q t
  set x := w016952 N q t
  set e := w121947 N q d t
  set B := T * (e + 1) + w398810 + w648733 + x + 4 with hB
  have w703352 : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : w648733 + 1 ≤ B := by omega
  have w600512 : w398810 + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have w789047 : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (w362988 N q t + 1) * (w398810 + 1) ≤ B ^ 3 * (w398810 + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans w703352).trans w789047)
  have h2 : (x + 1) * T * (1 + x * w648733) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * w648733 ≤ (x + 1) * (w648733 + 1) := by nlinarith
    have e2 : T * ((x + 1) * (w648733 + 1)) ≤ B * (B * B) := Nat.mul_le_mul w703352 (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * w648733) ≤ (x + 1) * (T * ((x + 1) * (w648733 + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := w703352.trans w789047
  calc (w362988 N q t + 1) * (w398810 + 1) + (x + 1) * T * (1 + x * w648733) + T
      ≤ B ^ 3 * (w398810 + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (w398810 + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ w600512
    _ = B ^ 4 := by ring

private theorem w703269 (N q d t u : ℕ) : w658495 N q d t ≤ w040448 N q d t u := by
  unfold w040448
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega

private theorem w883171 (N q d t u : ℕ) : 1 ≤ w040448 N q d t u := by
  unfold w040448
  exact Nat.one_le_pow _ _ (by omega)

end num


def w108618 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (i : Fin d) (g : Fin q) :
    v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1 :=
  ∏ k, w199037 p _ (w080701.w702044 p) (X (w295913.u g k, i)) ^ w988487 N q t

section rel
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)

private theorem w557355 :
    w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.v054334, i)) -
            w199037 p _ (w080701.w702044 p) (X (w295913.v034202, i)) *
              ∏ g, w108618 p N q d t i g ∈
      w783971 p (w080701.w702044 p) (w401937 N q t + 1) (w040448 N q d t u)
        (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1)) := by
  have h := w855810 N q d t u p R σ B w546357 M M₀ w403562 j₁ j₂ (.inr (.inr (.inl 1))) i
      (w883171 N q d t u)
  convert h using 1
  simp [w404638, w826097, w316148, w108618, map_sub, map_mul, map_prod, map_pow]

private theorem w956291 :
    (∑ g : Fin q, w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
        (X (w295913.A g, i)) * ∏ g' ∈ Finset.univ.erase g, w108618 p N q d t i g') -
        C ((M : w080701.w702044 p) ^ w492922 N q t) ∈
      w783971 p (w080701.w702044 p) (w401937 N q t + 1) (w040448 N q d t u)
        (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1)) := by
  have h := w855810 N q d t u p R σ B w546357 M M₀ w403562 j₁ j₂ (.inr (.inr (.inr (.inr 0)))) i
    (w883171 N q d t u)
  convert h using 1
  simp [w404638, w826097, w316148, w108618, w275360, map_sub, map_mul, map_prod, map_pow, map_sum]
end rel

section phi
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem w195296 (J : Submodule K (v129527 K dep)) {φ' ψ' V : v129527 K dep} {S D : ℝ}
    (T : ℕ) (hS : 0 ≤ S)
    (hD : 0 ≤ D) (hφ : φ' ∈ w271546 p dep K 1 1) (hψ : ψ' ∈ w271546 p dep K 1 1) (hV : V ∈ w271546 p dep K 1 S)
    (hrel : φ' - ψ' * V ∈ J) {Z : v129527 K dep}
    (w512847 : Z ∈ Submodule.span K {V ^ T} * w271546 p dep K 1 D ⊔ J * w271546 p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * w271546 p dep K 1 (D + T * (1 + S)) ⊔
      J * w271546 p dep K 1 (D + T * (1 + S)) := by
  have w404670 : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have w101686 : ψ' ^ T ∈ w271546 p dep K 1 T := by simpa using w539713 hψ T
  have w969259 : (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈ w271546 p dep K 1
      (T * (1 + S)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' : j < T := Finset.mem_range.1 hj
    have h1 := w294710 (w539713 hφ j) (w539713 (w294710 hψ hV) (T - 1 - j))
    refine w166390 p ?_ h1
    have w415066 : (j : ℝ) + ((T - 1 - j : ℕ) : ℝ) ≤ T := by
      have : j + (T - 1 - j) ≤ T := by omega
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ ((T - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiff : φ' ^ T - (ψ' * V) ^ T ∈ J * w271546 p dep K 1 (T * (1 + S)) := by
    rw [(geom_sum₂_mul φ' (ψ' * V) T).symm.trans (mul_comm _ _)]
    exact Submodule.mul_mem_mul hrel w969259
  have w477261 : Submodule.span K {(ψ' * V) ^ T} ≤
      Submodule.span K {φ' ^ T} ⊔ J * w271546 p dep K 1 (T * (1 + S)) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have e : (ψ' * V) ^ T = φ' ^ T - (φ' ^ T - (ψ' * V) ^ T) := by ring
    rw [SetLike.mem_coe, e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right hdiff)
  have hle : Submodule.span K {ψ' ^ T} * (Submodule.span K
      {V ^ T} * w271546 p dep K 1 D ⊔ J * w271546 p dep K 1 D) ≤
      Submodule.span K {φ' ^ T} * w271546 p dep K 1 (D + T * (1 + S)) ⊔ J * w271546 p dep K 1
          (D + T * (1 + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton,
        ← mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * w271546 p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * w271546 p dep K 1 (T * (1 + S))) * w271546 p dep K 1 D :=
            mul_le_mul' w477261 le_rfl
        _ = Submodule.span K {φ' ^ T} * w271546 p dep K 1 D ⊔
              J * (w271546 p dep K 1 (T * (1 + S)) * w271546 p dep K 1 D) := by
                rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
          refine sup_le_sup (mul_le_mul' le_rfl (w166390 p (by linarith)))
              (mul_le_mul' le_rfl ?_)
          refine (w514702 p _ _).trans (w166390 p (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * w271546 p dep K 1 D) =
            J * (Submodule.span K {ψ' ^ T} * w271546 p dep K 1 D) := by
            rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * w271546 p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (w514702 p _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact w101686
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (w166390 p (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) w512847)
end phi


section frame
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (w080701.w702044 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)

private theorem w826365 (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p))
    (Q : v129527 (w080701.w702044 p) fun _ : Fin N => w401937 N q t + 1) :
    ev (w080701.w702044 p) _ (w545571 p N q d t σ B M i g a) Q =
      ev (w080701.w702044 p) (fun _ : Fin N => w401937 N q t + 1)
          (fun k => w317477 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
          (w080701.w702044 p) (w295913.u g k, i) ^ w362988 N q t * w111473 p N q d t M i g a k)
        (ev (w080701.w702044 p) _ (w258180 p (w080701.w702044 p) (w401937 N q t) N (w634090 p N q d σ B i g))
            Q) := by
  rw [w545571]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← w968919]

private theorem w923681 {α : Type} (i : Fin d) (s : Finset α) {c : ℝ}
    {f : α → v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1}
    (h : ∀ x, f x ∈ w271546 p _ (w080701.w702044 p) 1 c) :
    ∏ x ∈ s, f x ∈ w271546 p _ (w080701.w702044 p) 1 (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (w539713 (w786542 p (K := w080701.w702044 p) (ι := w295913 N q d × Fin d) (w401937 N q t)
        (w295913.v034202, i)) 0 :)
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.card_insert_of_notMem hg, Nat.cast_succ, add_one_mul,
        add_comm _ c]
    exact w294710 (h g) ih

private theorem w661695 (i : Fin d) (g : Fin q) :
    w108618 p N q d t i g ∈ w271546 p _ (w080701.w702044 p) 1 (w492922 N q t) := by
  refine w166390 p ?_ (w923681 p N q d t i _ fun k => w539713 (w786542 p _ _) _)
  rw [Finset.card_univ, Fintype.card_fin, mul_one]
  exact_mod_cast (Nat.mul_le_mul_left N (Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans_eq
      (by unfold w492922; ring)

private theorem w283342 (w667821 : w185718) (w184031 : w484407) (hN : 1 ≤ N)
    (hM : ¬ (p : ℤ) ∣ M)
    (w557112 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p))
    (P : v129527 (w080701.w702044 p) fun _ : Fin N => w401937 N q t + 1) (γ : ℝ) (hP : P ∈ w548977 p _ _ 1 γ)
    (w528902 : 0 ≤ γ) (hγ : γ ≤ w040448 N q d t u)
    (w472461 : ∀ f j, ev (w080701.w702044 p) _ (w258180 p (w080701.w702044 p) (w401937 N q t) N
        (w634090 p N q d σ B i f)) P ∈
      w360719 p _ _ (w502878 {j}) (w852908 N q t * w757562 N q d t + 1)) (g : Fin q) :
    ev (w080701.w702044 p) _ (w946235 p N q d (w401937 N q t + 1) i a) P ∈
      Submodule.span (w080701.w702044 p) {w108618 p N q d t i g ^ w757562 N q d t} * w271546 p _ _ 1
          ((w362988 N q t + 1) * (γ + 1)) ⊔
        w783971 p (w080701.w702044 p) (w401937 N q t + 1) (w040448 N q d t u)
          (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1)) * w271546 p _ _ 1
              ((w362988 N q t + 1) * (γ + 1)) := by
  classical
  haveI : CharP (w080701.w702044 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (w080701.w702044 p)).injective p
  have hr0 : (0 : ℝ) ≤ (w362988 N q t : ℝ) + 1 := by positivity
  have hr1 : (0 : ℝ) ≤ (w362988 N q t : ℝ) := Nat.cast_nonneg _
  have hx : ev (w080701.w702044 p) _ (w946235 p N q d (w401937 N q t + 1) i a) P =
      ev (w080701.w702044 p) _ (w545571 p N q d t σ B M i g a + w413976 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i
          g a) P :=
    DFunLike.congr_fun (w480998 fun j => w819016 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ hM w557112
        i g a j) P
  have hsplit := w456605 (k := w040448 N q d t u) P hP hγ hr0
    (w545571 p N q d t σ B M i g a) (w413976 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a)
    (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1)) (w011266 p N q d t σ B M i g a)
    (fun j l hl => w109954 p N q d t σ B M i g a j hl)
    (fun j l hl => w017291 p N q d t σ B M i g a j hl) (fun j => rfl)
  rw [hx, ← sub_add_cancel (ev (w080701.w702044 p) _ (w545571 p N q d t σ B M i g a +
    w413976 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a) P)
        (∑ I ∈ (w073250 p _ (w080701.w702044 p) P).support with v957260 p 1 I < 1,
      ev (w080701.w702044 p) _ (w545571 p N q d t σ B M i g a) (D p (w080701.w702044 p) I P) *
        ev (w080701.w702044 p) _ (w413976 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (w166390 p (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : v957260 p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ v957260 p 1 I := w073840 (fun _ => zero_le_one) I
  have w670618 : w401937 N q t ≤ w362988 N q t :=
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans
        (Nat.le_mul_of_pos_right _ t.succ_pos)
  have w382668 := w278486 (fun _ : Fin N => w401937 N q t + 1)
      (fun _ : Fin N => w401937 N q t + 1) _ zero_le_one
    (fun k l hl => by simpa using w962078 p N (w634090 p N q d σ B i g) k hl)
    (w606670.2 fun b hb => (w423200.1 (w168005 I hP) b hb).le.trans (sub_le_self γ hI0))
  obtain ⟨Q', w949057, hQ'⟩ := w667821 p (w080701.w702044 p) _ N _ _ (w852908 N q t * w757562 N q d t)
      (fun k => (w295913.u g k, i)) _ _ _ w670618
    (fun k l hl => w322477 p N q d t M i g a k hl) w382668 fun k => by
      simpa using w184031 p (w080701.w702044 p) N _ _ P _ 1
        (w258959 (p := p) (N := N) (q := q) (d := d) σ B w557112 i g)
            (w472461 g) I hI1.le k
  have hbase : ev (w080701.w702044 p) _ (w545571 p N q d t σ B M i g a) (D p (w080701.w702044 p) I P) =
      w108618 p N q d t i g ^ w757562 N q d t * Q' := by
    rw [w826365, hQ', w108618, ← Finset.prod_pow]
    simp only [← pow_mul, w988487, mul_assoc]
  have w686919 : ev (w080701.w702044 p) _ (w413976 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a) (monomial I 1) ∈
      w271546 p _ (w080701.w702044 p) 1 (w362988 N q t + 1) := by
    have w295639 : (monomial I (1 : w080701.w702044 p)) ∈ w271546 p (fun _ : Fin N => w401937 N q t + 1)
        (w080701.w702044 p) 1
        (v957260 p 1 I) := w606670.2 fun b hb => by
          rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := w278486 (fun _ : Fin N => w401937 N q t + 1)
      (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w413976 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a) hr0
      (fun j l hl => w538999 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a j hl) w295639
    exact w166390 p (by nlinarith) h
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact w166390 p (by nlinarith) (w294710 w949057 w686919)
end frame


section top

theorem w971573 : w915491 := by
  intro w667821 w184031 N q d t u hN hd p _ hkp R _ σ B w546357 M M₀ w403562 j₁ j₂ hM w557112 i a P γ hP hγ w472461
  classical
  haveI : CharP (w080701.w702044 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (w080701.w702044 p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, w600782, map_zero, mul_zero]
    exact zero_mem _
  have w528902 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← w423200.1 hP b (mem_support_iff.2 hb)]
    exact w073840 (fun _ => zero_le_one) b
  have w369475 : γ ≤ w040448 N q d t u := hγ.trans (by exact_mod_cast w703269 N q d t u)
  have hr0 : (0 : ℝ) ≤ (w362988 N q t : ℝ) := Nat.cast_nonneg _
  set J := w783971 p (w080701.w702044 p) (w401937 N q t + 1) (w040448 N q d t u)
    (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1)) with w513829
  set D : ℝ := ((w362988 N q t : ℝ) + 1) * (γ + 1) with hD
  have hPx : ev (w080701.w702044 p) _ (w946235 p N q d (w401937 N q t + 1) i a) P ∈ w271546 p _
      (w080701.w702044 p) 1 D := by
    have w704251 : P ∈ w271546 p _ (w080701.w702044 p) 1 γ := w606670.2 fun b hb => (w423200.1 hP b hb).le
    have h := w278486 (fun _ : Fin N => w401937 N q t + 1)
      (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
      (w946235 p N q d (w401937 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using w302247 p N q d t i a j hl) w704251
    refine w166390 p ?_ h
    nlinarith
  have hc : ((M : w080701.w702044 p) ^ w492922 N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (w080701.w702044 p) p M).1 h)
  have h4 := w649926 p J (w108618 p N q d t i)
    (fun g => w199037 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (X (w295913.A g, i)))
    (fun _ => w492922 N q t) (w757562 N q d t) _ hc (w661695 p N q d t i) (fun g => w786542 p _ _)
    (w956291 p N q d t u σ B w546357 M M₀ w403562 j₁ j₂ i) hPx
    (fun g => w283342 p N q d t u σ B w546357 M M₀ w403562 j₁ j₂ w667821 w184031
        (by omega) hM w557112 i a P γ hP w528902 w369475 w472461 g)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul] at h4
  have hS0 : (0 : ℝ) ≤ q * w492922 N q t := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have w008639 : (0 : ℝ) ≤ D + q * w757562 N q d t * (1 + q * w492922 N q t) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith))
  have h5 := w195296 p J (w757562 N q d t) hS0 w008639 (w786542 p _ _)
      (w786542 p _ _)
    (by simpa using w923681 p N q d t i Finset.univ (w661695 p N q d t i))
    (w557355 p N q d t u σ B w546357 M M₀ w403562 j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine w689039 p _ _ ?_ h5
  have hq : (q : ℝ) ≤ w016952 N q t := Nat.cast_le.2 (Nat.le_mul_of_pos_right q (by omega))
  have w886785 := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) (w492922 N q t))
  have w473490 : (((w362988 N q t + 1) * (w658495 N q d t + 1) + (w016952 N q t + 1) * w757562 N q d t *
      (1 + w016952 N q t * w492922 N q t) + w757562 N q d t : ℕ) : ℝ) ≤ w857090 N q d t := by
    exact_mod_cast w650006 N q d t
  push_cast at w473490
  rw [hD]
  have hT : (0 : ℝ) ≤ w757562 N q d t := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ w016952 N q t := Nat.cast_nonneg _
  have h1 : ((w362988 N q t : ℝ) + 1) * (γ + 1) ≤ ((w362988 N q t : ℝ) + 1) * (w658495 N q d t + 1) := by
    have : γ ≤ w658495 N q d t := hγ
    nlinarith
  have h2 : (q : ℝ) * w757562 N q d t * (1 + q * w492922 N q t) ≤
      w016952 N q t * w757562 N q d t * (1 + w016952 N q t * w492922 N q t) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hq hT) (by linarith) (by linarith) (mul_nonneg hn hT)
  have h3 : (w757562 N q d t : ℝ) * (1 + q * w492922 N q t) ≤
      w757562 N q d t * (1 + w016952 N q t * w492922 N q t) := mul_le_mul_of_nonneg_left (by linarith) hT
  nlinarith
end top

end w403962.w560503.w338905

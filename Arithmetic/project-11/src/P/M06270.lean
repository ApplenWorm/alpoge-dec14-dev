import P.M41134
import P.M76977
import P.M81211
import Q.M31110
section

noncomputable section
namespace w403962.w560503
open w357961 w357961.w560388.w846893 MvPolynomial

section Filtration
variable {σ S : Type} [CommRing S]

private def w739323 (Φ : w548559.w560912 S) : w548559.w560912 (MvPolynomial σ S) where
  F x :=
    { carrier := {f | ∀ β, f.coeff β ∈ Φ.F x}
      zero_mem' := fun β => by rw [MvPolynomial.coeff_zero]; exact zero_mem _
      add_mem' := fun hf hg β => by rw [MvPolynomial.coeff_add]; exact add_mem (hf β) (hg β)
      neg_mem' := fun hf β => by rw [coeff_neg]; exact neg_mem (hf β) }
  one := fun β => by
    classical
    rw [coeff_one]
    split_ifs
    exacts [Φ.one, zero_mem _]
  mul := fun hf hg β => by
    classical
    rw [coeff_mul]
    exact sum_mem fun x _ => Φ.mul (hf _) (hg _)

private theorem w405972 {Φ : w548559.w560912 S} (hm : Monotone Φ.F) : Monotone (w739323 (σ := σ)
    Φ).F :=
  fun _ _ h _ hf β => hm h (hf β)

private theorem w319913 {p : ℕ} [Fact p.Prime] {Φ : w548559.w560912 S} {γ : ℤ} {m : ℕ} {a : WittVector p
    S}
    (ha : w548559.w265716 Φ γ m a) : w548559.w265716 (w739323 (σ := σ) Φ) γ m (WittVector.map (C : S →+*
        MvPolynomial σ S) a) :=
  fun j hj β => by
    classical
    rw [WittVector.map_coeff, coeff_C]
    split_ifs
    exacts [ha j hj, zero_mem _]
end Filtration

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact (Nat.Prime p)] in
private theorem w128216 {N m : ℕ} (j₁ j₂ : Fin N) (I : v174850 fun _ : Fin 2 => m +
    1) :
    v957260 p 1 (Finsupp.mapDomain (w235108 m j₁ j₂) I) = v957260 p 1 I := by
  unfold v957260
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by
      simp [add_smul])]
  rfl

private theorem w539898 {ι : Type} {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤
    γ') : w271546 p dep K 1 γ ≤ w271546 p dep K 1 γ' :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

private theorem w626846 {ι : Type} {dep : ι → ℕ} (γ γ' : ℝ) :
    w271546 p dep K 1 γ * w271546 p dep K 1 γ' ≤ w271546 p dep K 1 (γ + γ') :=
  Submodule.mul_le.2 fun _ ha _ hb => w294710 ha hb

private theorem w035294 {σ τ : Type} {h : MvPolynomial σ K} {δ : ℕ} (hh :
    h.IsHomogeneous δ)
    (g : σ → MvPolynomial τ K) (hg : ∀ i, (g i).IsHomogeneous 1) : (aeval g h).IsHomogeneous δ := by
  rw [h.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  have w795580 : ∑ i ∈ d.support, 1 * d i = δ := by
    have := hh (mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  have h1 := (isHomogeneous_C (σ := τ) (h.coeff d)).mul
    (IsHomogeneous.prod d.support (fun i => g i ^ d i) (fun i => 1 * d i) fun i _ => (hg i).pow (d
        i))
  rw [zero_add, w795580] at h1
  simpa [algebraMap_eq] using h1
end Lemmas


section w981461
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact (Nat.Prime p)] in
private theorem w666800 {ι S : Type} [CommRing S] [Algebra K S] {m : ℕ} (u : w300491 p ι S) (h :
    MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) u (w199037 p (fun _ : ι => m + 1) K h) = aeval (fun l => (u l).coeff 0 ^
        p ^ m) h := by
  rw [w199037, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f h) (funext fun l => ?_)
  have e : (w317477 p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : v973332 fun _ : ι
      => m + 1) := by
    simp [w317477]
    rfl
  rw [map_pow, e, Nat.add_sub_cancel]
  exact congrArg (· ^ p ^ m) (w695311 (K := K) u _)

private theorem w588574 {R : Type} [CommRing R] {n : ℕ} {a b : WittVector p R} (c
    : WittVector p R)
    (h : ∀ j < n, a.coeff j = b.coeff j) {k : ℕ} (hk : k < n) : (a * c).coeff k = (b *
        c).coeff k := by
  have ht : WittVector.truncate n a = WittVector.truncate n b := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2
  have h2 : WittVector.truncate n (a * c) = WittVector.truncate n (b * c) := by
      rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun x => TruncatedWittVector.coeff (⟨k, hk⟩ : Fin n) x) h2
  simpa only [WittVector.coeff_truncate] using h3
end w981461

def w705310 : Prop :=
  ∀ (m N₁ p : ℕ) [Fact p.Prime], (N₁ + 2 * m + 4) ^ (4 * m + 2) < p → ∀ (K : Type) [Field K]
    [CharP K p] (Q : v129527 K fun _ : Fin 2 => m + 1) (γ : ℝ), Q ≠ 0 → Q ∈ w548977 p _ K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
        δ ≤ (N₁ + 2 * m + 4) ^ (4 * m + 2) ∧ w199037 p _ K h ∈ w652669 p (4 * m + 3) Q

theorem w847371 (w076789 : w705310) (hC : w168927) (hR : w460365) (hE :
    w992931) (hI :
    w687895) : w891440 := by
  intro p _ K _ _ _ ι _ _ N m w878712 y hN hy hp P₀ γ hP0 w116809 hγ w768082 hNN j₁ j₂ hj
  have w598900 : Monotone (w100584 p (fun _ : ι => m + 1) K (m + 1)
      Finset.univ).F := w270500.w994173
  obtain ⟨huni, w060747, w640775, w908846⟩ := hR p K ι N m y hN hy
  choose! c w906234 w884151 hc0 using fun j (h : j ≠ j₁) => w908846 j₁ j h
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set ξ := w279867 p K m y j₁ with hξ
  set t := ξ.coeff 0 with ht
  set w345300 := w229949 p (m + 1) ξ with w981180
  let s : Fin N → WittVector p (MvPolynomial (v973332 fun _ : Fin N => m + 1) (v129527 K fun _ : ι => m +
      1)) :=
    w317477 p (fun _ : Fin N => m + 1) (v129527 K fun _ : ι => m + 1)
  let w175830 := Finset.univ.filter fun j : Fin N => j ≠ j₁ ∧ j ≠ j₂
  let w922812 : WittVector p (v129527 K fun _ : ι => m + 1) →+*
      WittVector p (MvPolynomial (v973332 fun _ : Fin N => m + 1) (v129527 K fun _ : ι => m +
          1)) := WittVector.map C
  let a : Fin (N - 1) → WittVector p (MvPolynomial (v973332 fun _ : Fin N => m + 1) (v129527 K fun _ : ι =>
      m + 1)) :=
    fun b => w922812 (c j₂ b) + ∑ j ∈ w175830, w922812 w345300 * s j * w922812 (c j b)
  let z := w776332 p K (v973332 fun _ : Fin N => m + 1) m N y a
  have hz : ∀ i, z i = w922812 (∑ b, c j₂ b * w317477 p (fun _ : ι => m + 1) K (y b i)) +
      ∑ j ∈ w175830, w922812 w345300 * s j * w922812 (∑ b, c j b * w317477 p (fun _ : ι => m + 1) K (y b i)) := by
    intro i
    simp only [z, w776332, a, w922812, map_sum, map_mul, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  have w221211 : ∀ j ∈ w175830, j ≠ j₁ ∧ j ≠ j₂ := fun j hj => (Finset.mem_filter.1 hj).2
  have w956283 : z j₂ = w922812 ξ := by
    rw [hz, w884151 j₂ hj.symm j₂ hj.symm, if_pos rfl, Finset.sum_eq_zero fun j w759742 => ?_, add_zero]
    rw [w884151 j (w221211 j w759742).1 j₂ hj.symm, if_neg (Ne.symm (w221211 j w759742).2), map_zero, mul_zero]
  have w884877 : ∀ i, i ≠ j₁ → i ≠ j₂ → z i = w922812 (ξ * w345300) * s i := by
    intro i hi1 w264240
    rw [hz, w884151 j₂ hj.symm i hi1, if_neg w264240, map_zero, zero_add, Finset.sum_eq_single i]
    · rw [w884151 i hi1 i hi1, if_pos rfl, map_mul]
      ring
    · intro j w759742 hji
      rw [w884151 j (w221211 j w759742).1 i hi1, if_neg (Ne.symm hji), map_zero, mul_zero]
    · intro w171713
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1, w264240⟩) w171713
  have hs : ∀ v : v973332 (fun _ : Fin N => m + 1), (s v.1.1).coeff v.1.2 = X v := by
    intro v
    simp only [s, w317477, WittVector.coeff_mk, dif_pos v.2] <;> rfl
  have w100591 : ∀ v : v973332 (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v := by
    intro v h1 h2
    rw [w884877 _ h1 h2]
    simp only [w922812]
    rw [w588574 (b := WittVector.map C (WittVector.teichmuller p t ^ (m + 1))) _
        (fun j hj => ?_) v.2]
    · rw [map_pow, WittVector.map_teichmuller, ← map_pow (WittVector.teichmuller p),
        w548559.w704070, hs,
        ← map_pow, ← map_pow, ← pow_mul]
    · rw [WittVector.map_coeff, WittVector.map_coeff]
      exact congrArg C (w721877 p _ (m + 1) ξ j hj)
  have w618577 : ∀ x, WittVector.map constantCoeff (w922812 x) = x := by
    intro x
    ext n
    simp [w922812, WittVector.map_coeff]
  have hs0 : ∀ j, WittVector.map constantCoeff (s j) = 0 := by
    intro j
    refine WittVector.ext fun n => ?_
    simp only [s, w317477, WittVector.map_coeff, WittVector.coeff_mk, WittVector.zero_coeff]
    split_ifs
    · exact constantCoeff_X (R := v129527 K fun _ : ι => m + 1) _
    · exact map_zero _
  have w695046 : WittVector.map constantCoeff (z j₁) = ∑ b, c j₂ b * w317477 p (fun _ : ι => m + 1) K (y
      b j₁) := by
    rw [hz, map_add, w618577, map_sum]
    simp only [map_mul, w618577, hs0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have w293047 := w060747 j₁
  have w846707 : t ∈ (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((N - 1 : ℕ) : ℤ) := by
    simpa using w293047 0 (Nat.zero_le _)
  have w859192 : w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((m : ℤ) * ((N - 1 :
      ℕ) : ℤ)) m w345300 := by
    rw [w981180, w229949]
    refine w548559.w265716.v078602 fun i hi => ?_
    have hi' : i < m + 1 := Finset.mem_range.1 hi
    have h1 := (w548559.w265716.w742607 (p := p) (m := m) w846707).pow (m + 1 - 1 - i)
    have hsub : w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (ξ - WittVector.teichmuller p t) := by
      rw [sub_eq_add_neg]
      exact w293047.add (w548559.w265716.w742607 w846707).v480196
    have h2 := hsub.v480196.pow i
    have e : (m + 1 - 1 - i : ℕ) + i = m := by omega
    exact (h1.mul h2).v712382 (by rw [← add_mul, ← Nat.cast_add, e])
  have w939158 : ∀ j, w548559.w265716 (w739323 (σ := v973332 fun _ : Fin N => m + 1)
      (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) 0 m (s j) := by
    have hX1 : ∀ (v : v973332 fun _ : Fin N => m + 1) (β : v174850 fun _ : Fin N => m + 1),
        (X v : MvPolynomial (v973332 fun _ : Fin N => m + 1) (v129527 K fun _ : ι => m + 1)).coeff β ∈
          (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F 0 := by
      classical
      intro v β
      rw [coeff_X']
      split_ifs
      · exact (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
      · exact zero_mem _
    intro j k _
    show ∀ β, _
    intro β
    simp only [s, w317477, WittVector.coeff_mk]
    split_ifs with hk
    · simpa using hX1 ⟨(j, k), hk⟩ β
    · simp
  have haI : ∀ b, w548559.w265716 (w739323 (σ := v973332 fun _ : Fin N => m + 1)
      (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) (((m + 1) * (N - 1) : ℕ) : ℤ) m (a
          b) := by
    intro b
    have hm' := w405972 (σ := v973332 fun _ : Fin N => m + 1) w598900
    refine w548559.w265716.add ?_ (w548559.w265716.v078602 fun j w759742 => ?_)
    · have h0 : (0 : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := by positivity
      have h1 : (0 : ℤ) ≤ (m : ℤ) := by positivity
      exact (w319913 (w906234 j₂ hj.symm b)).mono hm' (by push_cast; nlinarith)
    · exact (((w319913 w859192).mul (w939158 j)).mul (w319913 (w906234 j (w221211 j w759742).1 b))).v712382 (by
        push_cast; ring)
  obtain ⟨w923469, hex⟩ := hI p K N m j₁ j₂ hj P₀
  obtain ⟨b₀, w517734, w406721, hPb⟩ := hex hP0
  set w := w516728 m j₁ j₂ p b₀ with hw
  set w497977 := w808983 m j₁ j₂ K b₀ P₀ with w813494
  let u : Fin 2 → WittVector p (v129527 K fun _ : ι => m + 1) := ![∑ b, c j₂ b * w317477 p (fun _ : ι => m +
      1) K (y b j₁), ξ]
  have hK1 : ∀ I₂ : v174850 fun _ : Fin 2 => m + 1, v957260 p 1 I₂ ≤ 4 * m + 3 →
      t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (D p K I₂ w497977) ∈
        w768082 * w271546 p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ) := by
    intro I₂ hI₂
    have key := hE p K (v129527 K fun _ : ι => m + 1) N m j₁ j₂ hj P₀ b₀ w517734 w406721 u t z (by
        simpa [u] using w695046)
      (by simpa [u, w922812] using w956283) w100591 I₂
    rw [← hw, ← w813494] at key
    rw [← key]
    refine hC p K ι N m y _ γ w768082 ?_ ?_ (v973332 fun _ : Fin N => m + 1) ((m + 1) * (N - 1)) a
      (fun b j hj β => haI b j hj β) b₀
    · have h1 := w168005 (ω := 1) (Finsupp.mapDomain (w235108 m j₁ j₂) I₂) w116809
      refine w606670.2 fun a' ha' => ?_
      rw [w423200.1 h1 a' ha']
      have := w073840 (p := p) (ω := (1 : Fin N → ℝ)) (fun _ => zero_le_one) (Finsupp.mapDomain
          (w235108 m j₁ j₂) I₂)
      linarith
    · intro a'
      exact hNN a' _ (by rw [w128216]; exact hI₂)
  have hγ' := w923469 b₀ γ w517734 w116809
  rw [← hw, ← w813494] at hγ'
  have w718960 : (0 : ℝ) < p := by exact_mod_cast hp0
  have hpne : (p : ℝ) ≠ 0 := w718960.ne'
  have w950555 : 0 ≤ γ - (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by
    obtain ⟨a', ha'⟩ := MvPolynomial.support_nonempty.2 hPb
    rw [← w423200.1 hγ' a' ha']
    exact w073840 (fun _ => zero_le_one) a'
  have hw0 : (0 : ℝ) ≤ (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by positivity
  obtain ⟨h₀, δ₀, hh₀, w185332, hδ₀, w212747⟩ :=
    w076789 m w878712 p ((Nat.le_add_right _ _).trans_lt hp) K w497977 _ hPb hγ' (by linarith)
  have hgr := w202732 hγ' (w952297 (fun _ => Nat.le_add_left 1 m) w185332) w212747
  have hu : ∀ l, w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N : ℕ) : ℤ) m (u
      l) := by
    intro l
    fin_cases l
    · show w548559.w265716 _ ((N : ℕ) : ℤ) m (∑ b, c j₂ b * w317477 p (fun _ : ι => m + 1) K (y b j₁))
      exact w548559.w265716.v078602 fun b _ => ((w906234 j₂ hj.symm b).mul (huni _)).v712382
        (show ((N - 1 : ℕ) : ℤ) + 1 = ((N : ℕ) : ℤ) by omega)
    · show w548559.w265716 _ ((N : ℕ) : ℤ) m ξ
      exact w293047.mono w598900 (show ((N - 1 : ℕ) : ℤ) ≤ ((N : ℕ) : ℤ) by omega)
  have w137697 : t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (w199037 p (fun _ : Fin 2 => m + 1)
      K h₀) ∈
      w768082 * w271546 p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀) := by
    have hsub : Submodule.span K {x | ∃ I : v174850 fun _ : Fin 2 => m + 1, v957260 p 1 I ≤ 4 * m + 3 ∧
        ∃ A ∈ w271546 p (fun _ : Fin 2 => m + 1) K 1 δ₀, x = D p K I w497977 * A} ≤
        Submodule.comap ((LinearMap.mulLeft K (t ^ ((m + 1) * w))).comp (ev K (fun _ : Fin 2 => m
            + 1) u).toLinearMap)
          (w768082 * w271546 p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I₂, hI₂, A, hA, rfl⟩
      show t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (D p K I₂ w497977 * A) ∈
        w768082 * w271546 p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)
      rw [map_mul, ← mul_assoc]
      have h1 := hK1 I₂ hI₂
      have h2 : ev K (fun _ : Fin 2 => m + 1) u A ∈ w271546 p (fun _ : ι => m + 1) K 1 ((N : ℕ) * (δ₀
          : ℝ)) :=
        w270500.w435199 (fun _ => le_rfl) hu hA
      have h3 := Submodule.mul_mem_mul h1 h2
      rw [mul_assoc] at h3
      exact (Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul ha (w626846 _ _ hb)) h3
    exact hsub hgr
  have w000881 : ev K (fun _ : Fin 2 => m + 1) u (w199037 p (fun _ : Fin 2 => m + 1) K h₀) =
      aeval ![-w199037 p (fun _ : ι => m + 1) K (w700534 K y j₂), w199037 p (fun _ : ι => m + 1) K (w700534 K y
          j₁)] h₀ := by
    rw [w666800]
    refine congrArg (fun f => aeval f h₀) (funext fun l => ?_)
    fin_cases l
    · show (∑ b, c j₂ b * w317477 p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 ^ p ^ m =
        -w199037 p (fun _ : ι => m + 1) K (w700534 K y j₂)
      rw [hc0 j₂ hj.symm, w640775 j₂, neg_pow, neg_one_pow_char_pow, neg_one_mul]
    · show ξ.coeff 0 ^ p ^ m = w199037 p (fun _ : ι => m + 1) K (w700534 K y j₁)
      rw [w640775 j₁]
  have hP : 0 < p ^ m := pow_pos hp0 m
  have hdm := Nat.div_add_mod ((m + 1) * w + p ^ m - 1) (p ^ m)
  have w245098 := Nat.mod_lt ((m + 1) * w + p ^ m - 1) hP
  set E := ((m + 1) * w + p ^ m - 1) / p ^ m with w426862
  have w669210 : w ≤ w878712 * p ^ m := by
    have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos w718960 m
    have e : (w : ℝ) * p / (p : ℝ) ^ (m + 1) = w / (p : ℝ) ^ m := by
      rw [pow_succ]
      field_simp
    have h1 : (w : ℝ) / (p : ℝ) ^ m ≤ w878712 := by linarith
    rw [div_le_iff₀ w527694] at h1
    exact_mod_cast h1
  have w784535 : (m + 1) * w ≤ (m + 1) * (w878712 * p ^ m) := Nat.mul_le_mul_left _ w669210
  have w400209 : (m + 1) * w ≤ p ^ m * E ∧ p ^ m * E - (m + 1) * w < p ^ m ∧ E ≤ (m + 1) * w878712 := by
    have e : p ^ m * ((m + 1) * w878712 + 1) = (m + 1) * (w878712 * p ^ m) + p ^ m := by ring
    have h3 : p ^ m * E < p ^ m * ((m + 1) * w878712 + 1) := by
      rw [e]
      generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm w245098
      generalize p ^ m * E = w218171 at hdm ⊢
      generalize (m + 1) * (w878712 * p ^ m) = Y at w784535 ⊢
      generalize (m + 1) * w = X at hdm w784535
      generalize p ^ m = P at hdm w245098 hP ⊢
      omega
    refine ⟨?_, ?_, Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h3)⟩
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm w245098
      generalize p ^ m * E = w218171 at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm w245098 hP ⊢
      omega
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm w245098
      generalize p ^ m * E = w218171 at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm w245098 hP ⊢
      omega
  obtain ⟨w400209, w238992, w303042⟩ := w400209
  refine ⟨X 0 ^ E * aeval ![-X 1, X 0] h₀, E + δ₀, ?_, ?_, ?_, ?_⟩
  · have hinv : aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0] (aeval ![(-X 1 : MvPolynomial (Fin
      2) K), X 0] h₀) = h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      have e : (fun i : Fin 2 => aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0]
          (![(-X 1 : MvPolynomial (Fin 2) K), X 0] i)) = (X : Fin 2 → MvPolynomial (Fin 2) K) := by
        funext i
        fin_cases i <;> simp
      rw [e, aeval_X_left_apply]
    refine mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) fun h0 => hh₀ ?_
    rw [← hinv, h0, map_zero]
  · refine (isHomogeneous_X_pow (0 : Fin 2) E).mul (w035294 w185332 _ fun i =>
      ?_)
    fin_cases i
    · simpa using (isHomogeneous_X K (1 : Fin 2)).neg
    · simpa using isHomogeneous_X K (0 : Fin 2)
  · unfold w244155
    generalize (w878712 + 2 * m + 4) ^ (4 * m + 2) = B at hδ₀ ⊢
    generalize (m + 1) * w878712 = w933418 at w303042 ⊢
    omega
  · have w694113 : ∀ H : MvPolynomial (Fin 2) K, w199037 p (fun _ : ι => m + 1) K (aeval ![w700534 K y j₁, w700534
      K y j₂] H) =
        aeval ![w199037 p (fun _ : ι => m + 1) K (w700534 K y j₁), w199037 p (fun _ : ι => m + 1) K (w700534 K y
            j₂)] H := by
      intro H
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f H) (funext fun i => ?_)
      fin_cases i <;> simp
    have w033666 : aeval ![w199037 p (fun _ : ι => m + 1) K (w700534 K y j₁), w199037 p (fun _ : ι => m + 1) K (w700534
        K y j₂)]
        (aeval ![(-X 1 : MvPolynomial (Fin 2) K), X 0] h₀) =
        aeval ![-w199037 p (fun _ : ι => m + 1) K (w700534 K y j₂), w199037 p (fun _ : ι => m + 1) K (w700534 K y
            j₁)] h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f h₀) (funext fun i => ?_)
      fin_cases i <;> simp
    rw [w694113, map_mul, map_pow, aeval_X, w033666, ← w000881]
    simp only [Matrix.cons_val_zero]
    rw [w640775 j₁, ← hξ, ← ht, ← pow_mul, ← Nat.sub_add_cancel w400209, pow_add, mul_assoc]
    set r := p ^ m * E - (m + 1) * w with hr
    have w592256 : t ^ r ∈ w271546 p (fun _ : ι => m + 1) K 1 ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ)
        ^ (m + 1))) := by
      have h1 := w270500.w957321 (fun _ => le_rfl) w846707
      rw [w270500.w263582, Int.cast_natCast] at h1
      exact w539713 h1 _
    have w795580 : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) * δ₀ +
        (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ (w189719 N m w878712 : ℝ) := by
      have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos w718960 m
      have w227885 : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ ((N - 1 : ℕ) : ℝ) := by
        have e : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) = ((N - 1 : ℕ) : ℝ) * (r /
            (p : ℝ) ^ m) := by
          rw [pow_succ]
          field_simp
        have h5 : (r : ℝ) / (p : ℝ) ^ m ≤ 1 := by
          rw [div_le_one w527694]
          exact_mod_cast w238992.le
        rw [e]
        exact mul_le_of_le_one_right (by positivity) h5
      have w393929 : (m + 1) * (N - 1) * w878712 + N * w244155 m w878712 + (N -
          1) ≤ w189719 N m w878712 := by
        unfold w189719
        have h3 : N ≤ 4 * N * (m + 1) :=
          (Nat.le_mul_of_pos_left N (by norm_num)).trans (Nat.le_mul_of_pos_right _ m.succ_pos)
        have h2 : (m + 1) * (N - 1) ≤ 4 * N * (m + 1) := by
          rw [mul_comm]
          exact Nat.mul_le_mul_right _
            ((Nat.sub_le N 1).trans (Nat.le_mul_of_pos_left N (by norm_num)))
        have w911673 : (m + 1) * (N - 1) * w878712 ≤ 4 * N * (m + 1) * w878712 := Nat.mul_le_mul_right _ h2
        have h7 : N * w244155 m w878712 ≤ 4 * N * (m +
            1) * w244155 m w878712 := Nat.mul_le_mul_right _ h3
        have w376869 : N - 1 ≤ 4 * N * (m + 1) := (Nat.sub_le N 1).trans h3
        have e : 4 * N * (m + 1) * (w244155 m w878712 + w878712 + 1) =
            4 * N * (m + 1) * w244155 m w878712 + 4 * N * (m + 1) * w878712 + 4 * N * (m +
                1) := by ring
        rw [e]
        linarith
      have w214640 : ((((m + 1) * (N - 1) * w878712 + N * w244155 m w878712 + (N - 1) : ℕ)) :
          ℝ) ≤ w189719 N m w878712 := by
        exact_mod_cast w393929
      have w424746 : (δ₀ : ℝ) ≤ w244155 m w878712 := by
        have : δ₀ ≤ w244155 m w878712 := hδ₀.trans (Nat.le_add_right _ _)
        exact_mod_cast this
      have w615323 : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ ≤ (((m + 1) * (N - 1) : ℕ) : ℝ) * w878712 :=
        mul_le_mul_of_nonneg_left hγ (by positivity)
      have w168020 : (N : ℝ) * δ₀ ≤ N * w244155 m w878712 := mul_le_mul_of_nonneg_left w424746 (by
          positivity)
      push_cast at w214640 w615323 ⊢
      linarith
    have hle : w768082 * (w271546 p (fun _ : ι => m + 1) K 1 ((((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) *
        δ₀) *
        w271546 p (fun _ : ι => m + 1) K 1 ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)))) ≤
        w768082 * w271546 p (fun _ : ι => m + 1) K 1 (w189719 N m w878712 : ℝ) :=
      Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul ha (((w626846 _ _).trans
          (w539898 w795580)) hb)
    have h4 := Submodule.mul_mem_mul w137697 w592256
    rw [mul_assoc] at h4
    rw [show t ^ r * (t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (w199037 p (fun _ : Fin 2 =>
        m + 1) K h₀)) =
      t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (w199037 p (fun _ : Fin 2 => m + 1) K
          h₀) * t ^ r from
      mul_comm _ _]
    exact hle h4

end w403962.w560503

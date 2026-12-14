module
public import P.M46906
public import P.M68421
public import P.M35972
public import P.M74472

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V w439130.V.v756704 w439130.V.v621234
  w439130.V.v621234.w170170 w439130.V.w618655 w439130.V.w618655.v477383
open w439130.w966260.Core (v827334 w647678)
open w439130.w966260.v542217 (w007973)

private theorem w500194 (hfix : v519249) (hlift : w567295)
    {γ Φ B : Type} [Fintype Φ] {s : ℕ} (𝓜 : v827334 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hH : w072041 𝓜 I) (hC : w233324 𝓜 I) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n t : ℕ) (c : γ → WittVector p K) (hn : 0 < n) (hc : w094771 I c) :
    ∃ ρ : w300491 p Φ (v129527 (w007973 K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ w271546 p _ K 1 (w257417 𝓜 * v957260 p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : w300491 p (Fin s) A) (Θ : WittVector p A)
        (v : w300491 p Φ A), w884527 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : v174850 fun _ : Fin s => n, t ≤ v957260 p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (w223361 : WittVector p A) (v' : w300491 p Φ A),
          w884527 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) w223361 v' ∧
          ∀ f, w647678 n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f))) := by
  obtain ⟨fa, fa', fb, w621253, hC⟩ := hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  set w239340 := w100584 p (fun _ : Φ => m + 1) K (m + 1) Finset.univ
  have w469143 : Monotone w239340.F := w548559.w957124 _
  set v₀ : w300491 p Φ (w007973 K (m + 1) Φ) := w317477 p (fun _ : Φ => m + 1) K
  set c₀ : γ → WittVector p (w007973 K (m + 1) Φ) :=
    fun g => WittVector.map (algebraMap K (w007973 K (m + 1) Φ)) (c g) with w495693
  have hv₀ : ∀ f, v₀ f ∈ (w852681 w239340 m).F 1 := fun f =>
    (w278581 (p := p) (dep := fun _ : Φ => m + 1) (K := K) (n := m + 1) Finset.univ f m).v712382
      (by simp)
  have hc₀ : ∀ g, c₀ g ∈ (w852681 w239340 m).F 1 := fun g =>
    w258332 w469143 m zero_le_one (w548559.w265716.w220534 (S := w007973 K (m + 1) Φ) (fun x => by
      rw [MvPolynomial.algebraMap_eq]; exact w548559.w789809 _ x) (c g))
  have hT₀ : ∀ i, v₀ (𝓜.fr 𝓜.root i) ∈ (w852681 w239340 m).F 1 := fun i => hv₀ _
  have w796717 : v₀ fa - v₀ fa' ∈ (w852681 w239340 m).F 1 := sub_mem (hv₀ fa) (hv₀ fa')
  have w639332 : ∀ N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (w007973 K (m + 1) Φ)),
      N ∈ (w739323 (w852681 w239340 m) (fun _ : Unit ⊕ Fin s => 0) 0).F (w152042 𝓜) →
        ∀ a, w548559.w265716 w239340 (w152042 𝓜) m (N.coeff a) := fun N hN a => by
    have := (w024321 _ _ _ N).1 hN a
    rwa [zero_mul, add_zero] at this
  obtain ⟨η, hη⟩ := hfix p (w007973 K (m + 1) Φ) Unit (Fin s) w239340 m (w152042 𝓜) t
    (fun _ => w146661 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fa - v₀ fa') (v₀ w621253)) w469143
    (fun _ => w639332 _ (w850074 𝓜 (w852681 w239340 m) (w258332 w469143 m) hc₀ hT₀ w796717
      (hv₀ w621253)))
    (fun _ a ha => w706544 𝓜 _ _ _ _ a ha)
  obtain ⟨η', w018422⟩ := hfix p (w007973 K (m + 1) Φ) Unit (Fin s) w239340 m (w152042 𝓜) t
    (fun _ => w611731 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fb)) w469143
    (fun _ => w639332 _ (w602805 𝓜 (w852681 w239340 m) (w258332 w469143 m) hc₀ hT₀ (hv₀ fb)))
    (fun _ a ha => w492902 𝓜 _ _ _ a ha)
  set w036358 := w317477 p (fun _ : Fin s => m + 1) (w007973 K (m + 1) Φ) with w882826
  set w454910 : WittVector p (w007973 K (m + 1) Φ) →+*
      WittVector p (v129527 (w007973 K (m + 1) Φ) fun _ : Fin s => m + 1) :=
    WittVector.map C with w357405
  set ρ : w300491 p Φ (v129527 (w007973 K (m + 1) Φ) fun _ : Fin s => m + 1) := fun f => w687699 𝓜 (w454910 ∘ c₀)
    (fun i => w454910 (v₀ (𝓜.fr 𝓜.root i))) (w454910 (v₀ fa - v₀ fa')) (w454910 (v₀ fb)) (w454910 ∘ v₀) w036358
    (η ()) (η' ()) f
    with w287924
  refine ⟨ρ, ?_, ?_⟩
  · set Ψ := w739323 w239340 (w724118 p : v973332 (fun _ : Fin s => m + 1) → ℕ) (2 * (w152042 𝓜 : ℤ))
    have hΨ : Monotone Ψ.F := w405972 w469143 _ _
    have hC' : ∀ {w γ'}, w ∈ (w852681 w239340 m).F γ' → w454910 w ∈ (w852681 Ψ m).F γ' := fun hw j hj => by
      change (w454910 _).coeff j ∈ Ψ.F _
      rw [w357405, WittVector.map_coeff]; exact w890533 _ _ (hw j hj)
    have w562688 : ∀ i, w036358 i ∈ (w852681 Ψ m).F 0 := fun i j hj => by
      have h : (w036358 i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by simp [w882826, w317477, hj]
      change (w036358 i).coeff j ∈ Ψ.F _
      rw [h, zero_mul]
      exact w300543 w469143 _ (by positivity) _
    have w911738 : ∀ ζ : w300491 p Unit (v129527 (w007973 K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m, ∀ J,
        ((ζ ()).coeff j).coeff J ∈ w239340.F (2 * (w152042 𝓜 : ℤ) * ∑ k, (w731930 p J k : ℤ))) →
          ζ () ∈ (w852681 Ψ m).F 0 := fun ζ h j hj J => by
      have hs : (∑ k, (w731930 p J k : ℤ)) = (Finsupp.weight (w724118 p) J : ℤ) := by
        rw [← w657401, Nat.cast_sum]
      have := h j hj J
      rw [hs] at this
      simpa using this
    have w608522 : ∀ f, ρ f ∈ (w852681 Ψ m).F (1 + (w507173 (𝓜.el f) + 1)) := fun f =>
      w803711 𝓜 (w852681 Ψ m) (w258332 hΨ m) (fun g => hC' (hc₀ g)) (fun i => hC' (hT₀ i))
        (hC' w796717)
        (hC' (hv₀ fb)) (fun f => hC' (hv₀ f)) w562688 (w911738 η fun j hj => (hη () j hj).2.1)
        (w911738 η' fun j hj => (w018422 () j hj).2.1) f
    set G := w092275 p (w007973 K (m + 1) Φ) (Fin s) (m + 1) with w540422
    have htop : ∀ w, w ∈ (w852681 (p := p) G m).F 0 := fun w j _ => by
      simpa using w235771 (w.coeff j)
    set w996064 := w087034 (w852681 G m) htop (-1)
    have w560246 : ∀ i, w036358 i ∈ w996064 := fun i j hj => w345947 i hj
    have w563183 : ∀ ζ : w300491 p Unit (v129527 (w007973 K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m,
        (ζ ()).coeff j ∈ w360719 p (fun _ : Fin s => m + 1) (w007973 K (m + 1) Φ) 1 ((p : ℝ) ^ j / p ^ m)) →
          ζ () ∈ w996064 := fun ζ h j hj => w574279 (h j hj)
    have w826302 : ∀ f, ρ f ∈ w996064 := fun f => w142212 𝓜 w996064 _ _ _ _ _ w560246
      (w563183 η fun j hj => (hη () j hj).1) (w563183 η' fun j hj => (w018422 () j hj).1) f
    intro f j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ hj
    have hG : ∀ a ∈ ((ρ f).coeff j).support, p ^ j ≤ Finsupp.weight (w724118 p) a := by
      have h1 := w826302 f j hj'
      have h2 : (ρ f).coeff j ∈ (w548559.w178168 (w007973 K (m + 1) Φ) fun v : v973332 (fun _ : Fin s => m + 1) =>
          -(w724118 p v : ℤ)).F (-((p ^ j : ℕ) : ℤ)) := by simpa [w540422, w092275] using h1
      exact (w548559.w978790).1 h2
    have hpj : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
    refine ⟨?_, fun J => ?_⟩
    · by_contra h0
      have := hG 0 (mem_support_iff.2 h0)
      rw [map_zero] at this
      omega
    · by_cases w513829 : J ∈ ((ρ f).coeff j).support
      swap
      · rw [notMem_support_iff.1 w513829]; exact zero_mem _
      have hw : ((p ^ j : ℕ) : ℤ) ≤ (Finsupp.weight (w724118 p) J : ℤ) := by
        exact_mod_cast hG J w513829
      have w080892 : (w507173 (𝓜.el f) : ℤ) ≤
          (Finset.univ.sup fun f => w507173 (𝓜.el f) : ℕ) := by
        exact_mod_cast Finset.le_sup (f := fun f => w507173 (𝓜.el f)) (Finset.mem_univ f)
      have hmem : ((ρ f).coeff j).coeff J ∈
          w239340.F ((w257417 𝓜 * Finsupp.weight (w724118 p) J : ℕ) : ℤ) := by
        refine w469143 ?_ (w608522 f j hj' J)
        push_cast at hw ⊢
        simp only [w257417]
        push_cast
        have e1 := mul_le_mul_of_nonneg_left hw
          (by positivity : (0 : ℤ) ≤ (w507173 (𝓜.el f) : ℤ) + 2)
        have e2 := mul_le_mul_of_nonneg_right (by linarith : (w507173 (𝓜.el f) : ℤ) + 2 ≤
          ((Finset.univ.sup fun f => w507173 (𝓜.el f) : ℕ) : ℤ) + 2)
          (by positivity : (0 : ℤ) ≤ (Finsupp.weight (w724118 p) J : ℤ))
        nlinarith
      have w500811 := (w548559.w335715 (w := w544844 p (m + 1) (Finset.univ : Finset Φ))).1 hmem
      rw [w271546, mem_restrictSupport_iff]
      intro a ha
      have h1 := w500811 a (Finset.mem_coe.1 ha)
      have h2 := w965482 (p := p) (dep := fun _ : Φ => m + 1) (n := m + 1) (fun _ => le_rfl)
        Finset.univ a
      have h3 := w615456 (p := p) J
      have hind : w502878 (Finset.univ : Finset Φ) = 1 := funext fun l => by simp [w502878]
      rw [hind] at h2
      change v957260 p 1 a ≤ (w257417 𝓜 : ℝ) * v957260 p 1 J
      have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
      have h4 : (Finsupp.weight (w544844 p (m + 1) (Finset.univ : Finset Φ)) a : ℝ) ≤
          w257417 𝓜 * (Finsupp.weight (w724118 p) J : ℝ) := by exact_mod_cast h1
      have h5 : v957260 p 1 a * (p : ℝ) ^ (m + 1) ≤
          ((w257417 𝓜 : ℝ) * v957260 p 1 J) * (p : ℝ) ^ (m + 1) := by
        rw [← h2, mul_assoc, h3]
        have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        nlinarith
      exact le_of_mul_le_mul_right h5 hpn
  · intro A _ _ T ε Θ v hP hε
    rcases subsingleton_or_nontrivial A with hA | hA
    · have : Subsingleton (WittVector p A) :=
        ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
      exact ⟨Θ, v,
        ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    set w929975 : γ → WittVector p A := fun g => WittVector.map (algebraMap K A) (c g) with w970366
    set w267604 : w007973 K (m + 1) Φ →+* A := (ev K (fun _ : Φ => m + 1) v).toRingHom with w765588
    set E : (v129527 (w007973 K (m + 1) Φ) fun _ : Fin s => m + 1) →+* A :=
      eval₂Hom w267604 fun x => (ε x.1.1).coeff x.1.2 with hE
    set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
    have w577065 : w094771 I w929975 := fun q hq => by
      have h := congrArg (WittVector.map (algebraMap K A)) (hc q hq)
      rw [map_zero] at h
      rw [← h, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom,
        RingHom.ext_int ((WittVector.map (algebraMap K A)).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
    obtain ⟨-, hinv, w432456, -, -⟩ := hH (WittVector p A) w929975 T Θ v w577065 hP.1 hP.2.1 hP.2.2
    obtain ⟨w196329, hb, he⟩ := hC (WittVector p A) w929975 T Θ v w577065 hP.1 hP.2.1 hP.2.2
    have s1 : ∀ w, WittVector.map E (w454910 w) = WittVector.map w267604 w := fun w =>
      WittVector.ext fun j => by simp [hE, w357405, WittVector.map_coeff]
    have s2 : ∀ g, WittVector.map w267604 (c₀ g) = w929975 g := fun g =>
      WittVector.ext fun j => by simp [w495693, w970366, w765588, WittVector.map_coeff]
    have w624511 : ∀ f, tr (WittVector.map w267604 (v₀ f)) = tr (v f) := fun f =>
      w920867 (K := K) (dep := fun _ : Φ => m + 1) v f
    have w886459 : ∀ i, tr (WittVector.map E (w036358 i)) = tr (ε i) := fun i =>
      w078448 w267604 ε i
    have w215507 : tr (v fa) - tr (v fa') = tr Θ := by rw [← map_sub, w196329]
    have w225853 : ∀ P ∈ w360719 p (fun _ : Fin s => m + 1) (w007973 K (m + 1) Φ) 1 t, E P = 0 :=
        fun P hP => by
      rw [P.as_sum, map_sum]
      refine Finset.sum_eq_zero fun J w513829 => ?_
      have w795580 : (t : ℝ) ≤ v957260 p 1 J := ((mem_restrictSupport_iff _).1 hP) (Finset.mem_coe.2 w513829)
      have h0 := hε J w795580
      simp only [ev, aeval_monomial, map_one, one_mul] at h0
      rw [hE, eval₂Hom_monomial, h0, mul_zero]
    have w277446 : ∀ x : v973332 (fun _ : Fin s => m + 1), IsNilpotent ((ε x.1.1).coeff x.1.2) :=
      w547684 (K := K) ε hε
    have w717110 : ∀ P : v129527 (w007973 K (m + 1) Φ) (fun _ : Fin s => m + 1), (∀ a ∈ P.support, a ≠ 0) →
        IsNilpotent (E P) := fun P hP => by
      have w477261 : P ∈ Ideal.span (X '' Set.univ) := mem_ideal_span_X_image.2 fun a ha => by
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (hP a ha)
        exact ⟨i, Set.mem_univ _, by simpa using hi⟩
      have hle : Ideal.span (X '' Set.univ) ≤ (nilradical A).comap E :=
          Ideal.span_le.2 fun _ ⟨x, _, hx⟩ => by
        rw [← hx]
        change E (X x) ∈ nilradical A
        rw [hE, eval₂Hom_X']
        exact mem_nilradical.2 (w277446 x)
      exact mem_nilradical.1 (hle w477261)
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have w428883 : IsNilpotent ((WittVector.map E (η ())).coeff 0) := by
      rw [WittVector.map_coeff]
      refine w717110 _ fun a ha h0 => ?_
      have h := ((mem_restrictSupport_iff _).1 (hη () 0 (Nat.zero_le m)).1) (Finset.mem_coe.2 ha)
      subst h0
      have w579870 : v957260 p 1 (0 : v174850 fun _ : Fin s => m + 1) = 0 := by simp [v957260]
      have : (0 : ℝ) < (p : ℝ) ^ 0 / p ^ m := div_pos (by simp) (pow_pos hp0 m)
      simp only [Set.mem_ofPred_eq, w579870] at h
      linarith
    have w276029 : ∀ (ζ : w300491 p Unit (v129527 (w007973 K (m + 1) Φ) fun _ : Fin s => m + 1))
        (N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (w007973 K (m + 1) Φ))),
        (∀ j ≤ m, (ζ () - eval₂ w454910 (Sum.elim ζ w036358) N).coeff j ∈ w360719 p _ (w007973 K (m + 1) Φ) 1 t) →
          tr (WittVector.map E (ζ ())) =
            eval₂Hom ((tr.comp (WittVector.map E)).comp w454910)
              (fun i => (tr.comp (WittVector.map E)) (Sum.elim ζ w036358 i)) N :=
      fun ζ N h => by
        have h1 : tr (WittVector.map E (ζ () - eval₂ w454910 (Sum.elim ζ w036358) N)) = tr 0 :=
          w548559.w763967.2 fun j hj => by
            rw [WittVector.map_coeff, WittVector.zero_coeff]; exact w225853 _ (h j hj)
        rw [map_sub, map_sub, map_zero, sub_eq_zero] at h1
        rw [h1, ← comp_eval₂Hom]
        rfl
    have w355243 : tr (WittVector.map E (η ())) = tr (-v w621253 * (w930919 w929975 (fun i => T i + ε i)
        (Θ + WittVector.map E (η ())) 𝓜.W - w930919 w929975 T Θ 𝓜.W -
        w930919 w929975 T Θ (Polynomial.derivative 𝓜.W) * WittVector.map E (η ()))) := by
      rw [w276029 η _ fun j hj => (hη () j hj).2.2, w681130]
      simp only [map_mul, map_neg, map_sub, map_add, w417466, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, w624511, w886459, w432456, w215507]
    have w579984 : tr (WittVector.map E (η' ())) = tr (-v fb * (w021680 w929975 (fun i => T i + ε i) 𝓜.dl -
        w021680 w929975 T 𝓜.dl) * (v fb + WittVector.map E (η' ()))) := by
      rw [w276029 η' _ fun j hj => (w018422 () j hj).2.2, w120290]
      simp only [map_mul, map_neg, map_sub, map_add, w377777, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, w624511, w886459, w432456]
    have w574023 : ∀ f, tr (WittVector.map E (ρ f)) = tr (w687699 𝓜 w929975 T Θ (v fb) v ε
        (WittVector.map E (η ())) (WittVector.map E (η' ())) f) := fun f => by
      simp only [w287924, w594404, Function.comp_def, s1, s2, w624511, w886459, w432456, map_sub, w215507]
    obtain ⟨w223361, v', hP', w214820⟩ := w123400 𝓜 hlift m fb w621253 hP hinv hb he
      (fun i => w277446 ⟨(i, 0), Nat.succ_pos m⟩) w428883 w355243 w579984
    refine ⟨w223361, v', hP', fun f => ?_⟩
    have h := w214820 f
    rw [w572502] at h ⊢
    rw [h, map_mul, map_mul, map_add, map_add, map_one, w574023]

private theorem w436303 {σ : Type} {g : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (h : w596923 g a) : w507173 a ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have h1 := (h.2 k).1
    have h2 := Polynomial.le_natDegree_of_mem_supp k hk
    have h3 := h.1
    omega

private theorem w779768 {σ : Type} {g : ℕ}
    {a : Polynomial (MvPolynomial σ ℤ)} (h : w596923 g a) :
    w507173 (Polynomial.derivative a) ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have w713276 : a.coeff (k + 1) ≠ 0 := fun h0 => by
      simp [Polynomial.mem_support_iff, Polynomial.coeff_derivative, h0] at hk
    have h1 : ((Polynomial.derivative a).coeff k).totalDegree ≤ g := by
      rw [Polynomial.coeff_derivative]
      refine (totalDegree_mul _ _).trans ?_
      have : ((k : MvPolynomial σ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
      rw [this, totalDegree_C, add_zero]
      exact (h.2 (k + 1)).1
    have h2 := Polynomial.le_natDegree_of_ne_zero w713276
    have h3 := h.1
    omega

private theorem w662657 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s g : ℕ}
    {𝓜 : v827334 γ s Φ B} (h : w674945 g 𝓜) : w257417 𝓜 ≤ 6 * g + 6 := by
  obtain ⟨-, hdl, hW, w298783, -⟩ := h
  have he : Finset.univ.sup (fun f => w507173 (𝓜.el f)) ≤ 2 * g :=
    Finset.sup_le fun f _ => w436303 (w298783 f)
  have hf : w152042 𝓜 ≤ 2 * g + 2 := by
    have := w436303 hW
    have := w779768 hW
    have := hdl.1
    simp only [w152042]
    omega
  simp only [w257417]
  omega

private theorem w057581 {a : ℕ} {G G' : ℕ → ℕ} (hG : v155653 a G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  obtain ⟨⟨hmono, w350180⟩, w571671⟩ := hG
  have w570746 : ∀ b, (b + 2) ^ 3 ≤ G b := fun b => by
    refine le_trans ?_ (w350180 b)
    have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
    calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
  have hle : ∀ b, b ≤ G b := fun b =>
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) (b + 2))).trans (w570746 b)
  have w175063 : G^[1] g ≤ G^[9] g := hmono.monotone_iterate_of_le_map (hle g) (by norm_num)
  have w724196 : 6 * g + 6 ≤ (g + 2) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  calc 6 * g + 6 ≤ (g + 2) ^ 3 := w724196
    _ ≤ G g := w570746 g
    _ = G^[1] g := rfl
    _ ≤ G^[9] g := w175063
    _ ≤ G' g := w571671 g

theorem w627152.w498749 : w426908 w221508 := by
  intro a G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨w257417 𝓜, (w662657 hB).trans (w057581 hG g),
    w500194 v572614 w567295.w364708 𝓜 I hH hC⟩

end w439130.V.v817492

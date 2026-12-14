import P.M00290
import P.M76950
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w231710
open Matrix Complex w810138 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
open Height
variable {g r M : ℕ}

theorem w213528 {k G : Type} [Field k] [NumberField k] [Field G] (K : Subfield G) (φ : k →+* G) (a : k) :
    IsAlgebraic K (φ a) := by
  haveI : CharZero G := (RingHom.charZero_iff φ.injective).1 inferInstance
  exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom φ.toRatAlgHom).tower_top K

theorem w769369 {S : w334845} {z : w492462 S} :
    w721260 S z ∈ S.o ↔ Tendsto (fun m => @w877789 _ (S.w086941 m) (z m) / S.h m) S.𝒰 (𝓝 0) := w360839
theorem w572864 {S : w334845} {z : w492462 S} {C : ℝ} (h : ∀ m, @w877789 _ (S.w086941 m) (z m) ≤ C * S.h m) : w721260 S z ∈ S.v129527 :=
  ⟨z, C, rfl, .of_forall fun m => (div_le_iff₀ (S.pos m)).2 (h m)⟩

theorem w367314 (good : w101002) (w841755 : w701186) (par : w410146) (w344779 : w540499) : w298588 := by
  classical
  intro h0 sz u1 w730566 flow w324956 w177334 tan w674115 w290733 _ g
  refine w143928.mono (w143928.v873474 (w143928.v873474 (sz g) (tan g)) (w143928.v873474 (w143928.v873474 (w674115 g) (good g))
    (show w143928 fun M => 4 ∣ M from ⟨4, by norm_num, fun _ _ h => h⟩))) ?_
  rintro M hM ⟨⟨⟨w779472, sz⟩, tan⟩, ⟨w674115, c, 𝒯, hg⟩, h4⟩ r 𝔲 D E _ V hV
  suffices H : ∀ θ, ∃ C : ℝ, ∀ p : w544874 D E V θ, ht p.y ≤ C * (w909225 p.k + p.t + Module.finrank ℚ p.k) by
    choose C hC using H
    refine ⟨∑ θ, |C θ|, fun T hT k k₁ _ _ y t a1 a2 a3 w560602 ⟨s, c, w747348, w583709, w462446⟩ w531508 w142267 => ?_⟩
    choose c' hc' using ((w841755 g r M _ 𝒯 hg).off T w560602.1).2
    obtain ⟨p1, p2, w042049⟩ := w708056 k w142267
    refine (hC (s, fun o => if w228282.co M T (o, c o) = 0 then c' o else c o, {j | w228282.co M T j = 0})
      ⟨T, k, k₁, inferInstance, inferInstance, y, t, hT, a1, a2, a3, w560602, w531508, w142267, w747348, fun o => ?_, fun μ hμ => ?_,
        fun _ => Iff.rfl⟩).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun θ _ => abs_nonneg (C θ)) (Finset.mem_univ _))) (by positivity))
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg w583709, if_neg ((w462446 μ hμ).trans_ne w583709), w462446 μ hμ]
  clear hg
  rintro ⟨s, c₀, Z⟩
  by_contra hn
  choose p hp using fun m : ℕ => not_forall.1 (not_exists.1 hn ((m : ℝ) + 1))
  clear hn
  have w358612 := fun m => w708056 _ (p m).wt
  have q0 : ∀ m, 0 < w909225 (p m).k + (p m).t + Module.finrank ℚ (p m).k := fun m => by
    linarith [(w358612 m).1, (w358612 m).2.1, (w358612 m).2.2]
  have w627172 := fun a C a0 ha => w578772 (a := a) (C := C) a0 ha q0 fun m => not_le.1 (hp m)
  let S : w334845 := ⟨hyperfilter ℕ, fun m => (p m).k, fun m => (p m).w086941, fun m => ht (p m).y,
    fun m => (mul_pos (by positivity) (q0 m)).trans (not_le.1 (hp m)),
    w627172 _ 1 (fun m => add_nonneg (w358612 m).1 (w358612 m).2.2.le) fun m => by linarith [(w358612 m).2.1]⟩
  obtain ⟨k₀, k₁, u1, w780697, w991243, u4⟩ := u1 S
  obtain ⟨e₁, he₁⟩ := w344779 r 𝔲 s (p 0).bij
  obtain ⟨e₂, 𝒢, he₂, h𝒢⟩ := par g r M 𝔲 D E V c₀ hV
  have pp : ∀ χ, w728383 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun μ => (he₁ μ).1, he₂⟩
  have hT : ∀ m, (p m).T ∈ w982834 g r := fun m => (p m).w715738.1
  have w919495 := fun m c => w450894 (fun e => (w674115 r 𝔲 D).1 _ (hT m) _ e (p m).ζ (p m).rat) c pp
  have cn := fun m => w521492 (M := M) (hT m).1
  obtain ⟨z, hz⟩ : ∃ z : w247873 g r M ⊕ (w892880 r ⊕ Fin D.n) → ∀ m, (p m).k,
      ∀ j m, (z j m : ℂ) = w902116 c₀ (Sum.elim e₁ e₂) (p m).T j := ⟨fun j m => ⟨_, w919495 m c₀ j⟩, fun _ _ => rfl⟩
  have w594299 : ∀ o c m, (z (.inl (o, c)) m : ℂ) = w228282.co M (p m).T (o, c) / w228282.co M (p m).T (o, c₀ o) := fun o c m => by
    rw [hz, w902116, Sum.elim_inl]
  have w872534 : ∀ c m, (z (.inl (none, c)) m : ℂ) = v455516 M (c₀ none) (v918804 (p m).T) c := fun c m => by
    rw [w594299, cn, cn, v455516]
  have w592866 : ∀ c, w721260 S (z (.inl (none, c))) ∈ k₀ := fun c => by
    refine u1.ge (w769369.2 (w627172 (fun m => w877789 (z (.inl (none, c)) m)) |w779472| (fun m => w307508 _) fun m => ?_))
    obtain ⟨y, hy⟩ : ∃ y : w529675 g M × w529675 g M → (p m).k,
        ∀ c, (y c : ℂ) = w814753 M (v918804 (p m).T) c.1 / w814753 M (v918804 (p m).T) c.2 :=
      ⟨fun c => ⟨w814753 M (v918804 (p m).T) c.1 / w814753 M (v918804 (p m).T) c.2, by
        have := w919495 m (fun _ => c.2) (.inl (none, c.1))
        rwa [w902116, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show z (.inl (none, c)) m = y (c, c₀ none) from Subtype.ext (by rw [w872534, hy, v455516])]
    exact (w100778 y _).trans ((sz _ (hT m).2 _ y (p m).ζ hy).trans (mul_le_mul (le_abs_self _)
      (by linarith [(w358612 m).2.1]) (add_nonneg (w358612 m).1 (w358612 m).2.2.le) (abs_nonneg _)))
  have w220534 : ∀ a (h : ∀ m, a ∈ (p m).k), w721260 S (fun m => ⟨a, h m⟩) ∈ k₀ := fun a h => u4 _
    (w213528 k₀ (((v387176 S.𝒰).comp (Pi.constRingHom ℕ ℂ)).comp (algebraMap (p 0).k ℂ)) ⟨a, h 0⟩)
  have w482155 : ∀ m o, w317680 M (v918804 (p m).T) (c₀ o) (w226452 (p m).T o) ≠ 0 := fun m o =>
    left_ne_zero_of_mul (w210605 (M := M) (hT m).1 o _ ▸ (p m).ne o)
  obtain ⟨n, hn⟩ := w177334 g M h4 hM
  choose v v1 v2 using fun m => triv (p m).k
  choose A _ hA using fun m o => hn (v918804 (p m).T) (hT m).2 (p m).k (c₀ none) (c₀ o) (w226452 (p m).T o)
    (fun c => z (.inl (none, c)) m) (fun c => z (.inl (o, c)) m) (v m) 0 (p m).ζ (cn m _ ▸ (p m).ne none) (w482155 m o)
    (fun c => ⟨w872534 c m, by rw [w594299, w210605 (hT m).1, w210605 (hT m).1, mul_div_mul_right _ _ (w994896.w714227 _)], v1 m _⟩)
    le_rfl (v2 m)
  choose 𝒟 W w513829 using w324956 g M h4 hM {c | (none, c) ∈ Z} (c₀ none)
  let w063846 : w704127 S (w570889 r) (w529675 g M) (w892880 r ⊕ Fin D.n) := ⟨k₀, fun o c => z (.inl (o, c)), fun χ => z (.inr χ), Sum.elim e₁ e₂,
    c₀, fun m => ⟨_, (p m).ζ⟩, fun c => z (.inl (none, c)), fun o b c m => A m o b c, W, fun m => v261831 M 𝔲 (p m).T,
    fun m => (p m).t, fun m => w393554 (c₀ none) (p m).T (p m).k⟩
  have L : w528174 w063846 (fun m => (p m).T) 𝒟 := ⟨hT, fun m => (p m).ne, fun o c => hz (.inl (o, c)), fun χ => hz (.inr χ),
    fun χ => (pp χ).1,
    fun _ => rfl, w872534, hA, fun m c₁ => w513829 c₁ _ (hT m).2 (Set.ext fun c => (cn m c ▸ (p m).w095070 (none, c) :))
      fun h => (p m).ne none (((p m).w095070 _).2 h), w220534 _ fun m => (p m).ζ, w592866⟩
  have hg := fun m => w407805 (c₀ := c₀) h0 (p m).w715738.2.2 (p m).ne (fun χ => (pp χ).1) (z · m) (hz · m)
  have ge : ∀ j, w063846.gen j = w721260 S (z j) := Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩
  haveI : Nonempty (w529675 g M) := ⟨c₀ none⟩
  refine L.fin (L.v014755 tan w177334 h4 hM u1 u4 (fun a ha => w780697.le ((IntermediateField.adjoin_le_iff
    (T := k₁.toIntermediateField fun x => w991243 x.2)).2 ?_ ha)) ?_
    ⟨fun m => (p m).wt, w627172 _ 1 (fun m => (w358612 m).2.1) fun m => by linarith [(w358612 m).1, (w358612 m).2.2]⟩
    (fun j m m' h h' => h (((p m).w095070 j).2 (((p m').w095070 j).1 h'))) (fun _ => rfl) (fun _ => rfl) pp) h0 w730566 w290733 flow tan
    E.toSubfield (fun a ha => w220534 a fun m => (p m).le ha) fun m Δ Y a1 a2 a3 w560602 =>
      (h𝒢 _ (p m).mem (p m).ne).2 Δ Y a1 a2 a3 (p m).w754461 (fun f hf => ?_) _ _ pp
  · rintro _ ⟨j, rfl⟩
    rw [ge]
    exact w780697.ge (w572864 fun m => (hg m).1 j)
  · by_contra hc
    have t1 : ∀ j, Tendsto (fun m => w877789 (z j m) / ht (p m).y) (hyperfilter ℕ) (𝓝 0) := fun j => by
      have a1 : w063846.gen j ∈ k₀ := not_not.1 (not_exists.1 hc j)
      rw [ge] at a1
      have a2 := (w769369 (S := S) (z := z j)).1 (u1.le a1)
      exact a2
    have t0 := ((tendsto_finset_sum Finset.univ fun j _ => t1 j).const_mul 4).const_mul
      (Fintype.card (w247873 g r M × w247873 g r M) : ℝ)
    rw [Finset.sum_const_zero, mul_zero, mul_zero] at t0
    refine absurd (ge_of_tendsto' t0 fun m => ?_) (not_le.2 zero_lt_one)
    refine ((one_le_div (show 0 < ht (p m).y from S.pos m)).2 ((hg m).2 ?_)).trans (le_of_eq ?_)
    · rintro (_ | μ)
      · exact .inl rfl
      by_cases hμ : μ ∈ s
      · exact .inl ((p m).nm μ hμ)
      refine .inr ⟨.inl μ, (he₁ μ).2.1 hμ, ?_⟩
      rintro (_ | μ') h
      · exact .inr rfl
      by_cases hμ' : μ' ∈ s
      · exact .inr ((p m).nm μ' hμ')
      · exact .inl ((he₁ μ).2.2 μ' hμ' fun e => h (congrArg some e))
    · rw [mul_div_assoc, mul_div_assoc, w711638 (z · m), Finset.sum_div]
  · have e : ∀ T : w300491 (g + r), w902116 c₀ (Sum.elim e₁ e₂) T ∘ Sum.map id .inr = w902116 c₀ e₂ T := fun T =>
      funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩)
    refine (w560602 (MvPolynomial.rename (Sum.map id .inr) f) fun m => ?_).mono fun s h => ?_
    · exact (MvPolynomial.aeval_rename _ _ _).trans ((congrArg (aeval · f) (e _)).trans
        ((h𝒢 _ (p m).mem (p m).ne).1 f hf))
    · exact (congrArg (aeval · f) (e _)).symm.trans ((MvPolynomial.aeval_rename _ _ _).symm.trans h)

end w228282.w642562.w231710

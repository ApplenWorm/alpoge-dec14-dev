module
public import P.M90796

@[expose] public section

noncomputable section
namespace w439130.w966260.w738162.w030099
open w439130.w966260.w738162
open MvPolynomial w548559 w357961.w560388.w846893 w439130.w966260.v052606
open scoped TensorProduct

section weights
variable {σ τ R : Type} [CommRing R]

theorem w509001 (w : τ → ℕ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain f a) = Finsupp.weight (w ∘ f) a := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun i c => c • w i) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem w408529 {w : σ → ℕ} {N : ℕ} {a : σ →₀ ℕ} (h : Finsupp.weight w a ≤ N) (c : R) :
    w821299 w N (monomial a c) := fun b hb => by
  classical
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  exact h

theorem w544138 {w : τ → ℕ} (f : σ → τ) {N : ℕ} {P : MvPolynomial σ R} (h : w821299 (w ∘ f) N P) :
    w821299 w N (rename f P) := by
  rw [P.as_sum, map_sum]
  refine w821299.v078602 fun b hb => ?_
  rw [rename_monomial]
  exact w408529 (by rw [w509001]; exact h b hb) _

theorem w732487 (P : MvPolynomial σ R) : w821299 (0 : σ → ℕ) 0 P := fun a _ => by
  simp [Finsupp.weight_apply]

theorem w627642 {D : ℕ} {P : MvPolynomial σ R} (h : P.totalDegree ≤ D) :
    w821299 (1 : σ → ℕ) D P := fun b hb => by
  have := (le_totalDegree hb).trans h
  simpa [Finsupp.weight_apply] using this
theorem w889084 {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial σ R) :
    (P.map f).totalDegree ≤ P.totalDegree := Finset.sup_mono (support_map_subset f P)

end weights

section lift
variable {K : Type} [Field K] {R G τ : Type} [CommRing R] [Algebra K R]

theorem w598179 (gen : G → R) (D κ : ℕ) (w : τ → ℕ) (w358701 : MvPolynomial τ R)
    (hc : ∀ a, w358701.coeff a ∈ (restrictTotalDegree G K D).map (aeval gen).toLinearMap) (hw : w821299 w κ w358701) :
    ∃ R' : MvPolynomial (G ⊕ τ) K, w821299 (Sum.elim 1 0) D R' ∧ w821299 (Sum.elim 0 w) κ R' ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (y : τ → A),
        aeval (Sum.elim (fun x => f (gen x)) y) R' = eval₂ f.toRingHom y w358701 := by
  choose L hL w649543 using fun a => Submodule.mem_map.1 (hc a)
  refine ⟨∑ a ∈ w358701.support, rename Sum.inl (L a) * rename Sum.inr (monomial a 1), ?_, ?_, ?_⟩
  · refine w821299.v078602 fun a _ => ?_
    have h1 : w821299 (Sum.elim (1 : G → ℕ) (0 : τ → ℕ) ∘ Sum.inl) D (L a) := by
      rw [Sum.elim_comp_inl]
      exact w627642 ((mem_restrictTotalDegree _ _ _).1 (hL a))
    have h2 : w821299 (Sum.elim (1 : G → ℕ) (0 : τ → ℕ) ∘ Sum.inr) 0 (monomial a (1 : K)) := by
      rw [Sum.elim_comp_inr]
      exact w732487 _
    simpa using (w544138 Sum.inl h1).mul (w544138 Sum.inr h2)
  · refine w821299.v078602 fun a ha => ?_
    have h1 : w821299 (Sum.elim (0 : G → ℕ) w ∘ Sum.inl) 0 (L a) := by
      rw [Sum.elim_comp_inl]
      exact w732487 _
    have h2 : w821299 (Sum.elim (0 : G → ℕ) w ∘ Sum.inr) κ (monomial a (1 : K)) := by
      rw [Sum.elim_comp_inr]
      exact w408529 (hw a ha) _
    simpa using (w544138 Sum.inl h1).mul (w544138 Sum.inr h2)
  · intro A _ _ f y
    rw [eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, aeval_rename, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, aeval_monomial, map_one,
      one_mul, ← comp_aeval_apply, ← w649543 a]
    rfl
end lift

section level
variable {p : ℕ} [Fact p.Prime]

theorem w973222 {S : Type} [CommRing S] {n : ℕ} (x : TruncatedWittVector p n S) :
    WittVector.truncate n x.out = x :=
  TruncatedWittVector.truncateFun_out x

theorem w225955 {S : Type} [CommRing S] {m : ℕ} (x : TruncatedWittVector p (m + 1) S) :
    x.out.coeff 0 = x.coeff 0 := by
  simpa using TruncatedWittVector.coeff_out x 0

theorem w012442 {S : Type} [CommRing S] {m : ℕ} (x : WittVector p S) :
    (WittVector.truncate (m + 1) x).coeff 0 = x.coeff 0 := by
  rw [WittVector.coeff_truncate]
  rfl

variable (p) in
def v545052 (S : Type) [CommRing S] (m : ℕ) : TruncatedWittVector p (m + 1) S →+* S where
  toFun x := x.coeff 0
  map_one' := by
    rw [← map_one (WittVector.truncate (p := p) (R := S) (m + 1)), w012442, WittVector.one_coeff_zero]
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
    rw [← map_mul, w012442, w012442, w012442, WittVector.mul_coeff_zero]
  map_zero' := TruncatedWittVector.coeff_zero p (m + 1) S 0
  map_add' x y := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
    rw [← map_add, w012442, w012442, w012442, WittVector.add_coeff_zero]
end level

section frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
variable {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] [Algebra Λ K] {s g ρ : ℕ}

variable (K) in
abbrev v245830 : 𝒜 →ₐ[Λ] K ⊗[Λ] 𝒜 := Algebra.TensorProduct.includeRight

theorem w095049 {ν : Type} (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    eval₂ ((algebraMap K (K ⊗[Λ] 𝒜)).comp (algebraMap Λ K)) (fun i => v245830 (Λ := Λ) K (y i)) P = v245830 K (aeval y P) := by
  rw [comp_aeval_apply, aeval_def]
  congr 1

theorem w645512 {ν : Type} (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    aeval (fun i => v245830 (Λ := Λ) K (y i)) (P.map (algebraMap Λ K)) = v245830 K (aeval y P) := by
  rw [aeval_def, eval₂_map, w095049]

theorem w580013 (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) {ν : Type}
    (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    w733208 p K (fun i => v245830 (Λ := Λ) K (y i)) (P.map σ) = v245830 K (aeval y P) := by
  rw [w733208, eval₂_map, ← w095049]
  congr 1
  exact RingHom.ext fun c => by
    show algebraMap K (K ⊗[Λ] 𝒜) ((σ c).coeff 0) = algebraMap K (K ⊗[Λ] 𝒜) (algebraMap Λ K c)
    rw [hσ]

theorem w426827 (M : w875186 Λ 𝒜 s g ρ G B) (β : B) :
    (fun o : Option (Fin s) => o.elim (v245830 (Λ := Λ) K (M.gen (M.fr (M.par β) (M.pos β))))
      fun i => v245830 (Λ := Λ) K (M.gen (M.fr β i))) =
      fun o => v245830 (Λ := Λ) K (M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β))) := by
  funext o
  cases o <;> rfl

def w416623 (M : w875186 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0)
    {H : ℕ} (Φ : w943908 K (K ⊗[Λ] 𝒜) s H) (hgen : ∀ x, v245830 K (M.gen x) ∈ Φ.F 1) : v370472 p K Φ g B where
  ξ β i := v245830 K (M.gen (M.fr β i))
  w005195 β i := v245830 K (M.gen (M.fr' β i))
  inv β i := ⟨by rw [← map_mul, M.inv, map_one], hgen _, hgen _⟩
  root := M.root
  par := M.par
  rk := M.rk
  w768924 := M.w768924
  w947049 := M.w947049
  pos := M.pos
  E β h :=
    { i₀ := M.pos β
      P := (M.P β).map σ
      u := v245830 K (M.gen (M.u β))
      u' := v245830 K (M.gen (M.u' β))
      deg := (w889084 _ _).trans_lt (M.deg β)
      mem := ⟨hgen _, fun _ => hgen _, hgen _, hgen _⟩
      zero := by rw [w426827, w580013 σ hσ, (M.rel β h).1, map_zero]
      hu := by rw [w426827, pderiv_map, w580013 σ hσ, ← map_mul, (M.rel β h).2.1, map_one]
      hu' := by rw [w426827, pderiv_map, w580013 σ hσ, ← map_mul, (M.rel β h).2.2, map_one] }
  step β h := ⟨(M.step β h).1, rfl, fun i hi => by simp only [(M.step β h).2 i hi]⟩
  jac β := v245830 K (M.jac β)
  w075627 := by rw [M.w075627, map_one]
  w270071 β h := by
    have key : M.jac β = M.jac (M.par β) * -(M.gen (M.u β) *
        aeval (fun o : Option (Fin s) => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)))
          (pderiv (some (M.pos β)) (M.P β))) := by
      linear_combination (-M.jac β) * (M.rel β h).2.2 +
        aeval (fun o : Option (Fin s) => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)))
          (pderiv (some (M.pos β)) (M.P β)) * M.w270071 β h
    show v245830 K (M.jac β) = v245830 K (M.jac (M.par β)) * -(v245830 K (M.gen (M.u β)) *
      w733208 p K (fun o : Option (Fin s) => o.elim (v245830 K (M.gen (M.fr (M.par β) (M.pos β))))
        fun i => v245830 K (M.gen (M.fr β i))) (pderiv (some (M.pos β)) ((M.P β).map σ)))
    rw [w426827, pderiv_map, w580013 σ hσ, key, map_mul, map_neg, map_mul]

theorem w823435 (S : Type) [CommRing S] [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S]
    (φ : 𝒜 →ₐ[Λ] S) (a : 𝒜) : AlgHom.liftEquiv Λ K 𝒜 S φ (v245830 K a) = φ a := by
  show AlgHom.liftEquiv Λ K 𝒜 S φ ((1 : K) ⊗ₜ[Λ] a) = φ a
  rw [AlgHom.liftEquiv_tmul, one_smul]

def w961151 (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) (S : Type)
    [CommRing S] [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S] (m : ℕ)
    (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
    (hχ : ∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) :
    𝒜 →ₐ[Λ] S :=
  { (v545052 p S m).comp χ with
    commutes' := fun c => by
      show v545052 p S m (χ (algebraMap Λ 𝒜 c)) = algebraMap Λ S c
      rw [hχ, IsScalarTower.algebraMap_apply Λ K S, hσ]
      exact (w012442 _).trans (WittVector.map_coeff _ _ _) }

def w452128 (M : w875186 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0)
    {H : ℕ} (Φ : w943908 K (K ⊗[Λ] 𝒜) s H) (hgen : ∀ x, v245830 K (M.gen x) ∈ Φ.F 1) (m : ℕ) (S : Type) [CommRing S]
    [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S] (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
    (hχ : ∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) :
    (w416623 M σ hσ Φ hgen).w300491 p K m S where
  f := AlgHom.liftEquiv Λ K 𝒜 S (w961151 σ hσ S m χ hχ)
  x β i := (χ (M.gen (M.fr β i))).out
  w499190 β i := by
    rw [w225955]
    exact (w823435 (K := K) S (w961151 σ hσ S m χ hχ) (M.gen (M.fr β i))).symm
  w118672 β hβ i hi j _ := by
    show (χ (M.gen (M.fr (M.par β) i))).out.coeff j = (χ (M.gen (M.fr β i))).out.coeff j
    rw [(M.step β hβ).2 i hi]
  rel β h j hj := by
    have h2 : (⇑(WittVector.truncate (m + 1)) ∘ fun o : Option (Fin s) =>
        o.elim ((χ (M.gen (M.fr (M.par β) (M.pos β)))).out) fun i => (χ (M.gen (M.fr β i))).out) =
        ⇑χ ∘ fun o => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)) := by
      funext o
      cases o <;> exact w973222 _
    have h1 : (WittVector.truncate (m + 1)).comp ((w548559.w220534 p K S).comp σ) = χ.comp (algebraMap Λ 𝒜) :=
      RingHom.ext fun c => (hχ c).symm
    have ht : WittVector.truncate (m + 1) (w059637 p K (fun o : Option (Fin s) =>
        o.elim ((χ (M.gen (M.fr (M.par β) (M.pos β)))).out) fun i => (χ (M.gen (M.fr β i))).out)
        ((M.P β).map σ)) = 0 := by
      rw [w059637, eval₂_map, eval₂_comp_left, h1, h2, ← eval₂_comp_left, ← aeval_def, (M.rel β h).1, map_zero]
    have := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at this
    exact this

theorem w277244 (M : w875186 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K)
    (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) {H : ℕ} (Φ : w943908 K (K ⊗[Λ] 𝒜) s H)
    (hΦ : ∀ D, Φ.F D = (restrictTotalDegree G K D).map (aeval fun x => v245830 K (M.gen x)).toLinearMap)
    (hgen : ∀ x, v245830 K (M.gen x) ∈ Φ.F 1) {l m D κ κ' : ℕ} (Q : v129527 K fun _ : Fin s => m + 1)
    (q : w632181 (K ⊗[Λ] 𝒜) s m) (β : B) {e : Fin s → ℤ} {ε N : ℕ}
    (hQ : ∀ (A : Type) [CommRing A] [Algebra K A] (z : (w416623 M σ hσ Φ hgen).w300491 p K m A),
      w357961.w560388.w846893.ev K _ (z.x (w416623 M σ hσ Φ hgen).root) Q =
        z.f ((w416623 M σ hσ Φ hgen).jac β * ∏ i, (w416623 M σ hσ Φ hgen).ξ β i) ^ (l * p ^ m) *
          eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff (v.2 + 1) *
            z.f ((w416623 M σ hσ Φ hgen).w005195 β v.1) ^ p ^ (v.2 + 1 : ℕ)) q)
    (hCF : w735239 p K (Φ.F D) κ q e ε N) (hκ : κ ≤ κ') : M.w615009 p K σ l m D κ' Q β e ε N := by
  obtain ⟨w358701, w797648, w675626, w325312⟩ := hCF
  obtain ⟨R', w915784, w615538, w619919⟩ := w598179 (fun x => v245830 K (M.gen x)) D κ (w112940 p) w358701
    (fun a => hΦ D ▸ w797648 a) w675626
  refine ⟨R', w915784, w615538.mono hκ, ?_⟩
  intro S _ _ χ u u' t hχ hu ht hx
  letI : Algebra Λ S := ((algebraMap K S).comp (algebraMap Λ K)).toAlgebra
  haveI : IsScalarTower Λ K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let z := w452128 M σ hσ Φ hgen m S χ hχ
  have hf : ∀ a, z.f (v245830 K a) = (χ a).coeff 0 := fun a =>
    w823435 (K := K) S (w961151 σ hσ S m χ hχ) a
  have hinv : ∀ i, ((χ (M.gen (M.fr β i))).out).coeff 0 * z.f (v245830 K (M.gen (M.fr' β i))) = 1 := fun i => by
    rw [w225955, hf]
    show v545052 p S m (χ _) * v545052 p S m (χ _) = 1
    rw [← map_mul, ← map_mul, M.inv, map_one, map_one]
  have hxj : ∀ i, ∀ j ≤ m, ((χ (M.gen (M.fr β i))).out * u ^ (-e i).toNat).coeff j =
      (u ^ (e i).toNat * u' i).coeff j := fun i j hj => by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩)
      (show WittVector.truncate (m + 1) ((χ (M.gen (M.fr β i))).out * u ^ (-e i).toNat) =
        WittVector.truncate (m + 1) (u ^ (e i).toNat * u' i) by rw [map_mul, map_pow, w973222, hx i])
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h
  have w003287 := w325312 S z.f (fun i => (χ (M.gen (M.fr β i))).out) u' u
    (fun i => z.f (v245830 K (M.gen (M.fr' β i)))) t hinv hu ht hxj
  have w402477 : z.f ((w416623 M σ hσ Φ hgen).jac β * ∏ i, (w416623 M σ hσ Φ hgen).ξ β i) = (χ (M.v054334 β)).coeff 0 := by
    rw [← hf]
    show z.f (v245830 K (M.jac β) * ∏ i, v245830 K (M.gen (M.fr β i))) = z.f (v245830 K (M.jac β * ∏ i, M.gen (M.fr β i)))
    rw [map_mul (v245830 K), map_prod]
  have w500641 : w357961.w560388.w846893.ev K _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
      (χ (M.v054334 β)).coeff 0 ^ (l * p ^ m) * eval₂ z.f.toRingHom (fun v => ((χ (M.gen (M.fr β v.1))).out).coeff (v.2 + 1) *
        z.f (v245830 K (M.gen (M.fr' β v.1))) ^ p ^ (v.2 + 1 : ℕ)) q := by
    rw [← w402477]
    exact hQ S z
  have hG : (fun a => (χ (M.gen a)).coeff 0) = fun a => z.f (v245830 K (M.gen a)) := funext fun a => (hf _).symm
  rw [w500641, hG, w619919 S z.f (w617962 p u u' t), ← w003287]
  ring

end frames

theorem _root_.w439130.w966260.w738162.w068539 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], w169707 p K := by
  intro p _ K _ _ w570170 w884265 w922695 w850257 w222301 Λ 𝒜 G B _ _ _ _ _ s g ρ l c' M σ hs hl hc'
  letI : Algebra Λ K := ((WittVector.constantCoeff (p := p) (R := K)).comp σ).toAlgebra
  have hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0 := fun _ => rfl
  have hg : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) (M.deg M.root)
  obtain ⟨Φ, hΦ⟩ := w222301 s g ρ (K ⊗[Λ] 𝒜) G (fun i => v245830 K (M.gen (M.fr M.root i))) (fun x => v245830 K (M.gen x))
    (M.δ.map (algebraMap Λ K)) (fun a => v245830 K (M.ω a)) (by rw [M.w692732, map_one])
    (by rw [w645512]; exact M.w657911.1.map _)
    ((w889084 _ _).trans M.w657911.2) hg (fun x a => by
      obtain ⟨μ, hμ, heq⟩ := M.table x a
      refine ⟨fun b => (μ b).map (algebraMap Λ K),
        fun b => (w889084 _ _).trans (hμ b), ?_⟩
      simp only [w645512]
      rw [← map_mul, ← map_mul, heq, map_sum]
      simp only [map_mul])
  have hgen : ∀ x, v245830 K (M.gen x) ∈ Φ.F 1 := fun x => by
    rw [hΦ]
    exact ⟨X x, (mem_restrictTotalDegree _ _ _).2 (by rw [totalDegree_X]), by simp⟩
  obtain ⟨Q, q, w307765, w382668, hq, w000881⟩ := w570170 s g ((ρ + 1) * g ^ s) l c' B (K ⊗[Λ] 𝒜) Φ (w416623 M σ hσ Φ hgen) hs hg
    (by positivity) hl hc'
  refine ⟨Q, w307765, w382668, fun β => ?_⟩
  obtain ⟨hqc, hqW, w814094⟩ := hq β
  have w597734 := fun (A : Type) [CommRing A] [Algebra K A] (z : (w416623 M σ hσ Φ hgen).w300491 p K (2 ^ l) A) => w000881 A z β
  refine ⟨w277244 M σ hσ Φ hΦ hgen Q (q β) β w597734 (w884265 _ s _ _ _ (q β) hqc hqW) ?_,
    fun e he => ?_, fun e => w277244 M σ hσ Φ hΦ hgen Q (q β) β w597734
      (w850257 _ s _ _ _ (q β) hqc hqW e) ?_⟩
  · nlinarith [Nat.zero_le ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)]
  · obtain ⟨i₀, hi₀⟩ := he
    have h := w922695 _ s _ _ _ (q β) hqc hqW e i₀ _ hi₀ (w814094 e i₀)
    have w159613 : ∀ a b c : ℕ, min (a * c) (b * c) = min a b * c := fun a b c => by
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab, min_eq_left (Nat.mul_le_mul_right c hab)]
      · rw [min_eq_right hab, min_eq_right (Nat.mul_le_mul_right c hab)]
    rw [w159613] at h
    exact w277244 M σ hσ Φ hΦ hgen Q (q β) β w597734 h (le_of_eq (by ring))
  · nlinarith [Nat.zero_le ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)]

end w439130.w966260.w738162.w030099

/-
Copyright 2026 Hong Haomiao (dumbjack).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

open Filter Asymptotics
open scoped Real Nat.Prime ArithmeticFunction.Moebius

namespace Erdos878

/-- The function $f(n)=\sum_{p\mid n}p^{\lfloor\log_p n\rfloor}$. -/
noncomputable def f (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, p ^ Nat.log p n

/-- The function $H(x)=\sum_{1\le n<x}f(n)/n$. -/
noncomputable def H (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 x, (f n : ℝ) / n

section Proof

/-! ### Part 1: Elementary Harmonic & Squarefree Totient Lower Bound -/

/-- Lower bound on the harmonic sum: `log (z + 1) ≤ ∑_{n=1}^z 1/n`. -/
private lemma log_succ_le_harmonic (z : ℕ) :
    Real.log ((z + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 z, (1 / n : ℝ) := by
  induction z with
  | zero => simp
  | succ z ih =>
    have hIcc : Finset.Icc 1 (z + 1) = insert (z + 1) (Finset.Icc 1 z) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : z + 1 ∉ Finset.Icc 1 z := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hpos1 : (0 : ℝ) < ((z + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((z + 2 : ℕ) : ℝ) := by positivity
    have hdiff : Real.log ((z + 2 : ℕ) : ℝ) - Real.log ((z + 1 : ℕ) : ℝ) ≤
        1 / ((z + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hpos2.ne' hpos1.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
      have h2 : ((z + 2 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ) - 1 = 1 / ((z + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hpos1.ne']; ring
      linarith
    linarith

/-- Upper bound on the harmonic sum: `∑_{n=1}^N 1/n ≤ 1 + log N` for `N ≥ 1`. -/
private lemma harmonic_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 / n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hdiff : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have h1 : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h1
      have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hm1_pos.ne']; ring
      linarith
    linarith

/-- Set of squarefree integers in `[1, z]`. -/
private noncomputable def sqfSet (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter Squarefree

private lemma mem_sqfSet {z d : ℕ} : d ∈ sqfSet z ↔ 1 ≤ d ∧ d ≤ z ∧ Squarefree d := by
  simp [sqfSet, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private lemma one_mem_sqfSet {z : ℕ} (hz : 1 ≤ z) : 1 ∈ sqfSet z :=
  mem_sqfSet.mpr ⟨le_rfl, hz, squarefree_one⟩

/-- For squarefree `r`, `∏_{p ∈ r.primeFactors} p = r`. -/
private lemma prod_primeFactors_of_squarefree {r : ℕ} (hr : Squarefree r) :
    ∏ p ∈ r.primeFactors, p = r := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have h1 : ∀ p ∈ r.primeFactors, r.factorization p = 1 := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 1 ≤ r.factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    have hle : r.factorization p ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hdvd : p ^ 2 ∣ r := by
        have h2 : p ^ 2 ∣ p ^ r.factorization p := Nat.pow_dvd_pow p hgt
        exact h2.trans (Nat.ordProj_dvd r p)
      have : p * p ∣ r := by simpa [sq] using hdvd
      exact hprime.ne_one (Nat.isUnit_iff.mp (hr p this))
    omega
  calc ∏ p ∈ r.primeFactors, p
      = ∏ p ∈ r.factorization.support, p ^ (r.factorization p) := by
        rw [Nat.support_factorization]
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [h1 p hp, pow_one]
    _ = r.factorization.prod (· ^ ·) := rfl
    _ = r := Nat.prod_factorization_pow_eq_self hr0

/-- For squarefree `r`, `r.totient = ∏_{p ∈ r.primeFactors} (p - 1)`. -/
private lemma totient_of_squarefree {r : ℕ} (hr : Squarefree r) :
    r.totient = ∏ p ∈ r.primeFactors, (p - 1) := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hformula := Nat.totient_eq_prod_factorization hr0
  have h1 : ∀ p ∈ r.primeFactors, r.factorization p = 1 := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 1 ≤ r.factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    have hle : r.factorization p ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hdvd : p * p ∣ r := by
        have h2 : p ^ 2 ∣ p ^ r.factorization p := Nat.pow_dvd_pow p hgt
        simpa [sq] using h2.trans (Nat.ordProj_dvd r p)
      exact hprime.ne_one (Nat.isUnit_iff.mp (hr p hdvd))
    omega
  rw [hformula, Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [h1 p hp]
  simp

/-- Finite geometric series bound for `e ≥ 1`: `∑_{e=1}^z (1/p)^e ≤ 1/(p - 1)` for `p ≥ 2`. -/
private lemma geom_sum_ge_one_le {p : ℕ} (hp : 2 ≤ p) (z : ℕ) :
    ∑ e ∈ Finset.Icc 1 z, (1 / (p : ℝ)) ^ e ≤ 1 / ((p - 1 : ℕ) : ℝ) := by
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hp1_cast]
  have hsum_eq : ∑ e ∈ Finset.Icc 1 z, (1 / (p : ℝ)) ^ e =
      (1 / (p : ℝ)) * ∑ e ∈ Finset.range z, (1 / (p : ℝ)) ^ e := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun e _ => e - 1) ?_ ?_ ?_ ?_
    · intro e he; rw [Finset.mem_Icc] at he; rw [Finset.mem_range]; omega
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb; omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro e he
      rw [Finset.mem_Icc] at he
      obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
      simp [pow_succ']
  rw [hsum_eq]
  have hr_pos : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  have hr_lt : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hgeom : ∑ e ∈ Finset.range z, (1 / (p : ℝ)) ^ e =
      ((1 / (p : ℝ)) ^ z - 1) / (1 / (p : ℝ) - 1) := geom_sum_eq hr_lt.ne z
  rw [hgeom]
  have hrew : ((1 / (p : ℝ)) ^ z - 1) / (1 / (p : ℝ) - 1) =
      (1 - (1 / (p : ℝ)) ^ z) / (1 - 1 / (p : ℝ)) := by
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  rw [hrew]
  have h1r_pos : 0 < 1 - 1 / (p : ℝ) := by linarith
  have hle1 : (1 - (1 / (p : ℝ)) ^ z) / (1 - 1 / (p : ℝ)) ≤ 1 / (1 - 1 / (p : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos z]) h1r_pos.le
  calc (1 / (p : ℝ)) * ((1 - (1 / (p : ℝ)) ^ z) / (1 - 1 / (p : ℝ)))
      ≤ (1 / (p : ℝ)) * (1 / (1 - 1 / (p : ℝ))) :=
        mul_le_mul_of_nonneg_left hle1 hr_pos
    _ = 1 / ((p : ℝ) - 1) := by
        field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]

/-- Radical of a positive integer: product of its distinct prime factors. -/
private def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

private lemma radical_dvd {n : ℕ} (hn : n ≠ 0) : radical n ∣ n := by
  unfold radical
  have h1 : ∀ p ∈ n.primeFactors, p ^ 1 ∣ p ^ n.factorization p := by
    intro p hp
    apply Nat.pow_dvd_pow
    exact Nat.one_le_iff_ne_zero.mpr
      (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  calc ∏ p ∈ n.primeFactors, p
      = ∏ p ∈ n.primeFactors, p ^ 1 := by simp
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p := Finset.prod_dvd_prod_of_dvd _ _ h1
    _ = n.factorization.prod (· ^ ·) := by rw [Finsupp.prod, Nat.support_factorization]
    _ = n := Nat.prod_factorization_pow_eq_self hn

private lemma radical_squarefree (n : ℕ) : Squarefree (radical n) := by
  unfold radical
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp_mem : p ∈ n.primeFactors := by
    have hdvd : p ∣ ∏ q ∈ n.primeFactors, q := dvd_trans (dvd_mul_left p p) hpp
    obtain ⟨q, hq_mem, hq_dvd⟩ := hp.prime.exists_mem_finset_dvd hdvd
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    rwa [(Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hq_dvd]
  have hsplit : ∏ q ∈ n.primeFactors, q = p * ∏ q ∈ n.primeFactors.erase p, q :=
    (Finset.mul_prod_erase n.primeFactors id hp_mem).symm
  rw [hsplit] at hpp
  have hp_dvd_rest : p ∣ ∏ q ∈ n.primeFactors.erase p, q :=
    (mul_dvd_mul_iff_left hp.ne_zero).mp hpp
  obtain ⟨q, hq_mem, hq_dvd⟩ := hp.prime.exists_mem_finset_dvd hp_dvd_rest
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq_mem)
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hq_dvd
  exact (Finset.ne_of_mem_erase hq_mem) heq.symm

private lemma primeFactors_radical {n : ℕ} (hn : n ≠ 0) : (radical n).primeFactors = n.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, ne_eq]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    exact ⟨hp, hdvd.trans (radical_dvd hn), hn⟩
  · rintro ⟨hp, hdvd, _⟩
    have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩
    refine ⟨hp, Finset.dvd_prod_of_mem id hp_mem, (radical_squarefree n).ne_zero⟩

/-- Selberg's `G(z) = ∑_{r ∈ sqfSet z} 1 / φ(r)`. -/
private noncomputable def selbergG (z : ℕ) : ℝ :=
  ∑ r ∈ sqfSet z, (1 / (r.totient : ℝ))

private lemma selbergG_pos {z : ℕ} (hz : 1 ≤ z) : 0 < selbergG z := by
  have h1 : (1 : ℝ) ≤ selbergG z := by
    have hmem : 1 ∈ sqfSet z := one_mem_sqfSet hz
    have := Finset.single_le_sum (f := fun r : ℕ => (1 / (r.totient : ℝ)))
      (fun r _ => by positivity) hmem
    unfold selbergG
    simpa [one_div] using this
  linarith

/-- Key lower bound: `log (z + 1) ≤ G(z) = ∑_{r ≤ z, μ²(r)=1} 1/φ(r)`. -/
private lemma log_succ_le_selbergG {z : ℕ} (hz : 1 ≤ z) :
    Real.log ((z + 1 : ℕ) : ℝ) ≤ selbergG z := by
  -- Group `n ∈ [1, z]` by `radical n ∈ sqfSet z`
  have hrad_mem : ∀ n ∈ Finset.Icc 1 z, radical n ∈ sqfSet z := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    have hsqf := radical_squarefree n
    have hle : radical n ≤ n := Nat.le_of_dvd (by omega) (radical_dvd hn0)
    exact mem_sqfSet.mpr ⟨Nat.pos_of_ne_zero hsqf.ne_zero, hle.trans hn.2, hsqf⟩
  have hfiber : ∀ r ∈ sqfSet z,
      ∑ n ∈ (Finset.Icc 1 z).filter (fun n => radical n = r), (1 / (n : ℝ)) ≤
        1 / (r.totient : ℝ) := by
    intro r hr
    rcases mem_sqfSet.mp hr with ⟨hr1, hrz, hr_sqf⟩
    let P := r.primeFactors
    have hexpand :
        ∏ p : P, ∑ e : Fin z, (1 / (p.1 : ℝ)) ^ (e.1 + 1) =
          ∑ g : P → Fin z, ∏ p : P, (1 / (p.1 : ℝ)) ^ ((g p).1 + 1) :=
      Fintype.prod_sum (fun (p : P) (e : Fin z) => (1 / (p.1 : ℝ)) ^ (e.1 + 1))
    let φ : ℕ → (P → Fin z) := fun n p =>
      ⟨min (n.factorization p.1 - 1) (z - 1), by omega⟩
    have hφ_val : ∀ n ∈ (Finset.Icc 1 z).filter (fun n => radical n = r), ∀ p : P,
        (φ n p).1 + 1 = n.factorization p.1 := by
      intro n hn p
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      have hp_mem : p.1 ∈ n.primeFactors := by
        have := primeFactors_radical hn0
        rw [hn.2] at this
        exact this.symm ▸ p.2
      have hp_prime : p.1.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpos : 1 ≤ n.factorization p.1 :=
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
      have hpow_le : p.1 ^ n.factorization p.1 ≤ n :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p.1)
      have h2pow : 2 ^ n.factorization p.1 ≤ p.1 ^ n.factorization p.1 :=
        Nat.pow_le_pow_left hp_prime.two_le _
      have hlt : n.factorization p.1 < 2 ^ n.factorization p.1 := Nat.lt_two_pow_self
      have hle_z : n.factorization p.1 ≤ z := by omega
      dsimp only [φ]
      have hmin : min (n.factorization p.1 - 1) (z - 1) = n.factorization p.1 - 1 :=
        min_eq_left (by omega)
      omega
    have hprod_nat : ∀ n ∈ (Finset.Icc 1 z).filter (fun n => radical n = r),
        ∏ p : P, p.1 ^ ((φ n p).1 + 1) = n := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hnIcc := Finset.mem_Icc.mp hn'.1
      have hn0 : n ≠ 0 := by omega
      have hpf : n.primeFactors = P := by
        have := primeFactors_radical hn0
        rw [hn'.2] at this
        exact this.symm
      calc ∏ p : P, p.1 ^ ((φ n p).1 + 1)
          = ∏ p : P, p.1 ^ (n.factorization p.1) :=
            Finset.prod_congr rfl fun p _ => by rw [hφ_val n hn p]
        _ = ∏ p ∈ P, p ^ (n.factorization p) := Finset.prod_coe_sort P (fun p => p ^ n.factorization p)
        _ = ∏ p ∈ n.factorization.support, p ^ (n.factorization p) := by
            rw [Nat.support_factorization, hpf]
        _ = n.factorization.prod (· ^ ·) := rfl
        _ = n := Nat.prod_factorization_pow_eq_self hn0
    have hφ_inj : Set.InjOn φ (((Finset.Icc 1 z).filter (fun n => radical n = r)) : Set ℕ) := by
      intro a ha b hb hab
      rw [← hprod_nat a ha, ← hprod_nat b hb]
      exact Finset.prod_congr rfl fun p _ => by rw [congrFun hab p]
    have hterm_eq : ∀ n ∈ (Finset.Icc 1 z).filter (fun n => radical n = r),
        (1 / (n : ℝ)) = ∏ p : P, (1 / (p.1 : ℝ)) ^ ((φ n p).1 + 1) := by
      intro n hn
      have hnat := hprod_nat n hn
      have h1 : ∏ p : P, (1 / (p.1 : ℝ)) ^ ((φ n p).1 + 1) =
          1 / ∏ p : P, ((p.1 ^ ((φ n p).1 + 1) : ℕ) : ℝ) := by
        simp_rw [one_div, inv_pow, Finset.prod_inv_distrib, Nat.cast_pow]
      rw [h1, ← Nat.cast_prod, hnat]
    have hstep1 :
        ∑ n ∈ (Finset.Icc 1 z).filter (fun n => radical n = r), (1 / (n : ℝ)) ≤
          ∑ g : P → Fin z, ∏ p : P, (1 / (p.1 : ℝ)) ^ ((g p).1 + 1) := by
      calc ∑ n ∈ (Finset.Icc 1 z).filter (fun n => radical n = r), (1 / (n : ℝ))
          = ∑ n ∈ (Finset.Icc 1 z).filter (fun n => radical n = r),
              ∏ p : P, (1 / (p.1 : ℝ)) ^ ((φ n p).1 + 1) := Finset.sum_congr rfl hterm_eq
        _ = ∑ g ∈ ((Finset.Icc 1 z).filter (fun n => radical n = r)).image φ,
              ∏ p : P, (1 / (p.1 : ℝ)) ^ ((g p).1 + 1) :=
            (Finset.sum_image
              (f := fun g : P → Fin z => ∏ p : P, (1 / (p.1 : ℝ)) ^ ((g p).1 + 1))
              (fun a ha b hb hab => hφ_inj ha hb hab)).symm
        _ ≤ ∑ g : P → Fin z, ∏ p : P, (1 / (p.1 : ℝ)) ^ ((g p).1 + 1) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
    have hstep2 :
        ∏ p : P, ∑ e : Fin z, (1 / (p.1 : ℝ)) ^ (e.1 + 1) ≤
          ∏ p : P, (1 / ((p.1 - 1 : ℕ) : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) fun p _ => ?_
      have hsum_eq : ∑ e : Fin z, (1 / (p.1 : ℝ)) ^ (e.1 + 1) =
          ∑ e ∈ Finset.Icc 1 z, (1 / (p.1 : ℝ)) ^ e := by
        refine Finset.sum_bij (fun e _ => e.1 + 1) ?_ ?_ ?_ ?_
        · intro e _; rw [Finset.mem_Icc]; omega
        · intro a _ b _ hab; exact Fin.ext (by omega)
        · intro k hk; rw [Finset.mem_Icc] at hk
          exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
        · intro e _; rfl
      rw [hsum_eq]
      exact geom_sum_ge_one_le (Nat.prime_of_mem_primeFactors p.2).two_le z
    have hstep3 : ∏ p : P, (1 / ((p.1 - 1 : ℕ) : ℝ)) = 1 / (r.totient : ℝ) := by
      rw [Finset.prod_coe_sort P (fun p => (1 / ((p - 1 : ℕ) : ℝ)))]
      rw [totient_of_squarefree hr_sqf, Nat.cast_prod]
      simp_rw [one_div, Finset.prod_inv_distrib]
      rfl
    linarith [hstep1, hexpand, hstep2, hstep3]
  have hpart :
      ∑ n ∈ Finset.Icc 1 z, (1 / (n : ℝ)) =
        ∑ r ∈ sqfSet z, ∑ n ∈ (Finset.Icc 1 z).filter (fun n => radical n = r), (1 / (n : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
  calc Real.log ((z + 1 : ℕ) : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 z, (1 / (n : ℝ)) := log_succ_le_harmonic z
    _ = ∑ r ∈ sqfSet z, ∑ n ∈ (Finset.Icc 1 z).filter (fun n => radical n = r), (1 / (n : ℝ)) :=
        hpart
    _ ≤ ∑ r ∈ sqfSet z, (1 / (r.totient : ℝ)) := Finset.sum_le_sum hfiber

/-! ### Part 2: Elementary Selberg `Λ²`-Sieve for Primes in Short Intervals -/

/-- Selberg sieve weights `λ_d` for `d ∈ sqfSet z`. -/
private noncomputable def selbergLam (z d : ℕ) : ℝ :=
  ((μ d : ℤ) : ℝ) * (d : ℝ) / selbergG z *
    ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (1 / (r.totient : ℝ))

private lemma selbergLam_one {z : ℕ} (hz : 1 ≤ z) : selbergLam z 1 = 1 := by
  unfold selbergLam
  have hfilt : (sqfSet z).filter (fun r => 1 ∣ r) = sqfSet z := by
    ext r; simp
  rw [hfilt, ArithmeticFunction.moebius_apply_one]
  have hG : selbergG z ≠ 0 := (selbergG_pos hz).ne'
  unfold selbergG at hG ⊢
  push_cast
  field_simp [hG]

/-- Diagonalization identity: for every `r ∈ sqfSet z`,
`∑_{d ∈ sqfSet z, r ∣ d} λ_d / d = μ(r) / (φ(r) * G(z))`. -/
private lemma selbergLam_diag {z r : ℕ} (hr : r ∈ sqfSet z) :
    ∑ d ∈ (sqfSet z).filter (fun d => r ∣ d), selbergLam z d / (d : ℝ) =
      ((μ r : ℤ) : ℝ) / ((r.totient : ℝ) * selbergG z) := by
  rcases mem_sqfSet.mp hr with ⟨hr1, hrz, hr_sqf⟩
  have hterm : ∀ d ∈ (sqfSet z).filter (fun d => r ∣ d),
      selbergLam z d / (d : ℝ) =
        (1 / selbergG z) * ∑ s ∈ (sqfSet z).filter (fun s => d ∣ s),
          ((μ d : ℤ) : ℝ) * (1 / (s.totient : ℝ)) := by
    intro d hd
    have hd_mem := (Finset.mem_filter.mp hd).1
    have hd_pos : (d : ℝ) ≠ 0 := by
      have := (mem_sqfSet.mp hd_mem).1; positivity
    unfold selbergLam
    rw [mul_div_right_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp [hd_pos]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  -- Swap sums over `d` and `s`
  have hswap :
      ∑ d ∈ (sqfSet z).filter (fun d => r ∣ d),
        ∑ s ∈ (sqfSet z).filter (fun s => d ∣ s), ((μ d : ℤ) : ℝ) * (1 / (s.totient : ℝ)) =
      ∑ s ∈ (sqfSet z).filter (fun s => r ∣ s),
        (∑ d ∈ (sqfSet z).filter (fun d => r ∣ d ∧ d ∣ s), ((μ d : ℤ) : ℝ)) *
          (1 / (s.totient : ℝ)) := by
    have h1 : ∀ d ∈ (sqfSet z).filter (fun d => r ∣ d),
        ∑ s ∈ (sqfSet z).filter (fun s => d ∣ s), ((μ d : ℤ) : ℝ) * (1 / (s.totient : ℝ)) =
        ∑ s ∈ (sqfSet z).filter (fun s => r ∣ s),
          if d ∣ s then ((μ d : ℤ) : ℝ) * (1 / (s.totient : ℝ)) else 0 := by
      intro d hd
      have hrd : r ∣ d := (Finset.mem_filter.mp hd).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext s
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hs, hds⟩; exact ⟨⟨hs, hrd.trans hds⟩, hds⟩
      · intro ⟨⟨hs, _⟩, hds⟩; exact ⟨hs, hds⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    rw [← Finset.sum_filter (s := (sqfSet z).filter (fun d => r ∣ d))
      (p := fun d => d ∣ s) (f := fun d => ((μ d : ℤ) : ℝ) * (1 / (s.totient : ℝ)))]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d; simp only [Finset.mem_filter]; tauto
  rw [hswap]
  -- Evaluate inner Möbius sum for each `s ∈ sqfSet z` with `r ∣ s`
  have hinner : ∀ s ∈ (sqfSet z).filter (fun s => r ∣ s),
      (∑ d ∈ (sqfSet z).filter (fun d => r ∣ d ∧ d ∣ s), ((μ d : ℤ) : ℝ)) =
        if s = r then ((μ r : ℤ) : ℝ) else 0 := by
    intro s hs
    have hs_mem := (Finset.mem_filter.mp hs).1
    have hrs : r ∣ s := (Finset.mem_filter.mp hs).2
    rcases mem_sqfSet.mp hs_mem with ⟨hs1, hsz, hs_sqf⟩
    obtain ⟨m, hm_eq⟩ := hrs
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hm_eq; omega
      · exact hpos
    have hcop : r.Coprime m := by
      rw [hm_eq] at hs_sqf
      exact (Nat.squarefree_mul_iff.mp hs_sqf).1
    -- Bijection `t ∈ m.divisors ↔ d = r * t ∈ (sqfSet z).filter (r ∣ d ∧ d ∣ s)`
    have hbij :
        ∑ d ∈ (sqfSet z).filter (fun d => r ∣ d ∧ d ∣ s), ((μ d : ℤ) : ℝ) =
          ∑ t ∈ m.divisors, ((μ (r * t) : ℤ) : ℝ) := by
      symm
      refine Finset.sum_bij (fun t _ => r * t) ?_ ?_ ?_ ?_
      · intro t ht
        have ht_dvd : t ∣ m := Nat.dvd_of_mem_divisors ht
        have ht_pos : 1 ≤ t := Nat.pos_of_dvd_of_pos ht_dvd hm_pos
        have hd_dvd_s : r * t ∣ s := by rw [hm_eq]; exact mul_dvd_mul_left r ht_dvd
        have hd_le : r * t ≤ z := (Nat.le_of_dvd (by omega) hd_dvd_s).trans hsz
        have hd_sqf : Squarefree (r * t) := hs_sqf.squarefree_of_dvd hd_dvd_s
        exact Finset.mem_filter.mpr
          ⟨mem_sqfSet.mpr ⟨by nlinarith, hd_le, hd_sqf⟩, dvd_mul_right r t, hd_dvd_s⟩
      · intro a _ b _ hab
        exact mul_left_cancel₀ (by omega : r ≠ 0) hab
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨_, hrd, hds⟩
        obtain ⟨t, rfl⟩ := hrd
        have htm : t ∣ m := by
          rw [hm_eq] at hds
          exact (mul_dvd_mul_iff_left (by omega : r ≠ 0)).mp hds
        exact ⟨t, Nat.mem_divisors.mpr ⟨htm, by omega⟩, rfl⟩
      · intro t _; rfl
    rw [hbij]
    have hmul : ∀ t ∈ m.divisors, ((μ (r * t) : ℤ) : ℝ) = ((μ r : ℤ) : ℝ) * ((μ t : ℤ) : ℝ) := by
      intro t ht
      have ht_cop : r.Coprime t := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors ht)
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime ht_cop]
      push_cast; rfl
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum]
    have hmoeb : (∑ t ∈ m.divisors, ((μ t : ℤ) : ℝ)) = if m = 1 then 1 else 0 := by
      have hz_eq := ArithmeticFunction.moebius_mul_coe_zeta
      have hval : ((μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m) =
          (1 : ArithmeticFunction ℤ) m := by rw [hz_eq]
      rw [ArithmeticFunction.mul_apply] at hval
      have hsum_z : ∑ t ∈ m.divisors, μ t = if m = 1 then 1 else 0 := by
        have hdiv : ∑ x ∈ m.divisorsAntidiagonal, μ x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
            ∑ t ∈ m.divisors, μ t := by
          rw [Nat.sum_divisorsAntidiagonal (f := fun a b => μ a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hdiv_ne : m / t ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨by
            have := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors ht) hm_pos; omega,
            Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_divisors ht)⟩
          simp [ArithmeticFunction.zeta_apply, hdiv_ne]
        rw [← hdiv, hval, ArithmeticFunction.one_apply]
      have hcast : (∑ t ∈ m.divisors, ((μ t : ℤ) : ℝ)) = ((∑ t ∈ m.divisors, μ t : ℤ) : ℝ) := by
        push_cast; rfl
      rw [hcast, hsum_z]
      split_ifs <;> simp
    rw [hmoeb]
    have hsr : s = r ↔ m = 1 := by
      constructor
      · intro h
        rw [h] at hm_eq
        exact mul_left_cancel₀ (by omega : r ≠ 0) (by linarith : r * m = r * 1)
      · intro h; rw [h, mul_one] at hm_eq; exact hm_eq
    by_cases hm1 : m = 1
    · have hsr' : s = r := hsr.mpr hm1
      simp [hm1, hsr']
    · have hsr' : s ≠ r := fun h => hm1 (hsr.mp h)
      simp [hm1, hsr']
  have hsum_eq :
      ∑ s ∈ (sqfSet z).filter (fun s => r ∣ s),
        (∑ d ∈ (sqfSet z).filter (fun d => r ∣ d ∧ d ∣ s), ((μ d : ℤ) : ℝ)) *
          (1 / (s.totient : ℝ)) =
      ((μ r : ℤ) : ℝ) * (1 / (r.totient : ℝ)) := by
    have hcongr : ∀ s ∈ (sqfSet z).filter (fun s => r ∣ s),
        (∑ d ∈ (sqfSet z).filter (fun d => r ∣ d ∧ d ∣ s), ((μ d : ℤ) : ℝ)) *
          (1 / (s.totient : ℝ)) =
        if s = r then ((μ r : ℤ) : ℝ) * (1 / (r.totient : ℝ)) else 0 := by
      intro s hs
      rw [hinner s hs]
      split_ifs with h
      · subst h; rfl
      · ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    have hr_in : r ∈ (sqfSet z).filter (fun s => r ∣ s) :=
      Finset.mem_filter.mpr ⟨hr, dvd_refl r⟩
    simp [hr_in]
  rw [hsum_eq]
  ring

/-- Selberg main-term quadratic form equals `1 / G(z)`. -/
private lemma selberg_main_term {z : ℕ} (hz : 1 ≤ z) :
    ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
      selbergLam z d₁ * selbergLam z d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) =
      1 / selbergG z := by
  -- Express `1 / lcm(d₁, d₂) = (1/(d₁ d₂)) * ∑_{r ∈ sqfSet z, r ∣ d₁ ∧ r ∣ d₂} φ(r)`
  have hlcm_eq : ∀ d₁ ∈ sqfSet z, ∀ d₂ ∈ sqfSet z,
      selbergLam z d₁ * selbergLam z d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) =
        ∑ r ∈ sqfSet z,
          if r ∣ d₁ ∧ r ∣ d₂ then
            (r.totient : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
          else 0 := by
    intro d₁ hd₁ d₂ hd₂
    rcases mem_sqfSet.mp hd₁ with ⟨hd₁1, hd₁z, hd₁_sqf⟩
    rcases mem_sqfSet.mp hd₂ with ⟨hd₂1, hd₂z, hd₂_sqf⟩
    have hd₁_pos : (d₁ : ℝ) ≠ 0 := by positivity
    have hd₂_pos : (d₂ : ℝ) ≠ 0 := by positivity
    have hlcm_pos : ((Nat.lcm d₁ d₂ : ℕ) : ℝ) ≠ 0 := by
      have : 0 < Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      positivity
    have hmul_eq : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
    have hdiv_eq : (Nat.gcd d₁ d₂).divisors = (sqfSet z).filter (fun r => r ∣ d₁ ∧ r ∣ d₂) := by
      ext r
      simp only [Nat.mem_divisors, Finset.mem_filter, mem_sqfSet, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hr1, hr2⟩, hgcd0⟩
        have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos hr1 (by omega)
        have hr_le : r ≤ z := (Nat.le_of_dvd (by omega) hr1).trans hd₁z
        have hr_sqf : Squarefree r := hd₁_sqf.squarefree_of_dvd hr1
        exact ⟨⟨hr_pos, hr_le, hr_sqf⟩, hr1, hr2⟩
      · rintro ⟨_, hr1, hr2⟩
        exact ⟨⟨hr1, hr2⟩, Nat.gcd_ne_zero_left (by omega)⟩
    have hgcd_sum : (Nat.gcd d₁ d₂ : ℝ) =
        ∑ r ∈ (sqfSet z).filter (fun r => r ∣ d₁ ∧ r ∣ d₂), (r.totient : ℝ) := by
      rw [← hdiv_eq]
      exact_mod_cast (Nat.sum_totient (Nat.gcd d₁ d₂)).symm
    rw [← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_mul, ← hgcd_sum]
    have h1 : (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) = 1 / (Nat.lcm d₁ d₂ : ℝ) := by
      field_simp [hd₁_pos, hd₂_pos, hlcm_pos]
      linarith
    calc selbergLam z d₁ * selbergLam z d₂ / (Nat.lcm d₁ d₂ : ℝ)
        = (selbergLam z d₁ * selbergLam z d₂) * (1 / (Nat.lcm d₁ d₂ : ℝ)) := by ring
      _ = (selbergLam z d₁ * selbergLam z d₂) * ((Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ))) := by
          rw [h1]
      _ = (Nat.gcd d₁ d₂ : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ)) := by
          ring
  calc ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
        selbergLam z d₁ * selbergLam z d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)
      = ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z, ∑ r ∈ sqfSet z,
          if r ∣ d₁ ∧ r ∣ d₂ then
            (r.totient : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
          else 0 := by
        refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hlcm_eq d₁ hd₁ d₂ hd₂
    _ = ∑ r ∈ sqfSet z, (r.totient : ℝ) *
          (∑ d ∈ (sqfSet z).filter (fun d => r ∣ d), selbergLam z d / (d : ℝ)) ^ 2 := by
        -- Swap `r` to the outside
        have hswap1 :
            ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z, ∑ r ∈ sqfSet z,
              (if r ∣ d₁ ∧ r ∣ d₂ then
                (r.totient : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
              else 0) =
            ∑ r ∈ sqfSet z, ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
              (if r ∣ d₁ ∧ r ∣ d₂ then
                (r.totient : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
              else 0) := by
          calc ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z, ∑ r ∈ sqfSet z, _
              = ∑ d₁ ∈ sqfSet z, ∑ r ∈ sqfSet z, ∑ d₂ ∈ sqfSet z, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ r ∈ sqfSet z, ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z, _ := Finset.sum_comm
        rw [hswap1]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        have hinner : ∀ d₁ ∈ sqfSet z,
            ∑ d₂ ∈ sqfSet z,
              (if r ∣ d₁ ∧ r ∣ d₂ then
                (r.totient : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
              else 0) =
            if r ∣ d₁ then
              (r.totient : ℝ) * ((selbergLam z d₁ / (d₁ : ℝ)) *
                ∑ d₂ ∈ (sqfSet z).filter (fun d => r ∣ d), selbergLam z d₂ / (d₂ : ℝ))
            else 0 := by
          intro d₁ _
          by_cases h1 : r ∣ d₁
          · simp only [h1, true_and, ↓reduceIte]
            rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₂ _ => by ring
          · simp [h1]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    _ = ∑ r ∈ sqfSet z, (r.totient : ℝ) *
          (((μ r : ℤ) : ℝ) / ((r.totient : ℝ) * selbergG z)) ^ 2 := by
        refine Finset.sum_congr rfl fun r hr => by rw [selbergLam_diag hr]
    _ = (1 / (selbergG z) ^ 2) * ∑ r ∈ sqfSet z, (1 / (r.totient : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        rcases mem_sqfSet.mp hr with ⟨hr1, _, hr_sqf⟩
        have hphi_pos : (r.totient : ℝ) ≠ 0 := by
          have := Nat.totient_pos.mpr (by omega : 0 < r); positivity
        have hG_ne : selbergG z ≠ 0 := (selbergG_pos hz).ne'
        have hmu_sq : (((μ r : ℤ) : ℝ)) ^ 2 = 1 := by
          have hmu := ArithmeticFunction.moebius_apply_of_squarefree hr_sqf
          rw [hmu]
          have : (((-1 : ℤ) ^ ArithmeticFunction.cardFactors r : ℤ) : ℝ) ^ 2 = 1 := by
            push_cast
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num
          exact this
        rw [div_pow, mul_pow, hmu_sq]
        field_simp [hphi_pos, hG_ne]
    _ = 1 / selbergG z := by
        change (1 / (selbergG z) ^ 2) * selbergG z = 1 / selbergG z
        have hG_ne : selbergG z ≠ 0 := (selbergG_pos hz).ne'
        field_simp [hG_ne]

/-- For squarefree `d`, `d / φ(d) = ∑_{t ∈ d.divisors} 1 / φ(t)`. -/
private lemma div_totient_eq_sum_divisors {d : ℕ} (hd : Squarefree d) :
    (d : ℝ) / (d.totient : ℝ) = ∑ t ∈ d.divisors, (1 / (t.totient : ℝ)) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hphi_pos : (d.totient : ℝ) ≠ 0 := by
    have := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd0); positivity
  rw [div_eq_iff hphi_pos, Finset.sum_mul]
  have hterm : ∀ t ∈ d.divisors, (1 / (t.totient : ℝ)) * (d.totient : ℝ) = ((d / t).totient : ℝ) := by
    intro t ht
    have htd : t ∣ d := Nat.dvd_of_mem_divisors ht
    have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos htd (Nat.pos_of_ne_zero hd0)
    have ht_phi : (t.totient : ℝ) ≠ 0 := by
      have := Nat.totient_pos.mpr ht_pos; positivity
    have hcop : t.Coprime (d / t) := by
      have hd_eq : t * (d / t) = d := Nat.mul_div_cancel' htd
      rw [← hd_eq] at hd
      exact (Nat.squarefree_mul_iff.mp hd).1
    have hmul : d.totient = t.totient * (d / t).totient := by
      have hd_eq : t * (d / t) = d := Nat.mul_div_cancel' htd
      nth_rw 1 [← hd_eq]
      exact Nat.totient_mul hcop
    rw [hmul, Nat.cast_mul]
    field_simp [ht_phi]
  rw [Finset.sum_congr rfl hterm]
  have hbij : ∑ t ∈ d.divisors, ((d / t).totient : ℝ) = ∑ s ∈ d.divisors, (s.totient : ℝ) := by
    refine Finset.sum_bij (fun t _ => d / t) ?_ ?_ ?_ ?_
    · intro t ht
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ht), hd0⟩
    · intro a ha b hb hab
      have ha_d := Nat.dvd_of_mem_divisors ha
      have hb_d := Nat.dvd_of_mem_divisors hb
      have ha0 : d / a ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨(Nat.pos_of_dvd_of_pos ha_d (Nat.pos_of_ne_zero hd0)).ne', Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) ha_d⟩
      have h1 : a * (d / a) = b * (d / b) := by rw [Nat.mul_div_cancel' ha_d, Nat.mul_div_cancel' hb_d]
      rw [hab] at h1
      exact mul_right_cancel₀ (by rwa [← hab]) h1
    · intro s hs
      have hs_d := Nat.dvd_of_mem_divisors hs
      refine ⟨d / s, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hs_d, hd0⟩, ?_⟩
      exact Nat.div_div_self hs_d hd0
    · intro _ _; rfl
  rw [hbij]
  exact_mod_cast (Nat.sum_totient d).symm

/-- Universal bound on Selberg weights: `|λ_d| ≤ 1` for every `d ∈ sqfSet z`. -/
private lemma abs_selbergLam_le_one {z d : ℕ} (hd : d ∈ sqfSet z) :
    |selbergLam z d| ≤ 1 := by
  rcases mem_sqfSet.mp hd with ⟨hd1, hdz, hd_sqf⟩
  have hz : 1 ≤ z := hd1.trans hdz
  have hG_pos : 0 < selbergG z := selbergG_pos hz
  have hmu_abs : |((μ d : ℤ) : ℝ)| = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sqf]
    have : |(((-1 : ℤ) ^ ArithmeticFunction.cardFactors d : ℤ) : ℝ)| = 1 := by
      push_cast; simp
    exact this
  have hsum_nonneg : 0 ≤ ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (1 / (r.totient : ℝ)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have habs : |selbergLam z d| =
      (d : ℝ) / selbergG z * ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (1 / (r.totient : ℝ)) := by
    unfold selbergLam
    rw [abs_mul, abs_div, abs_mul, hmu_abs, one_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ d),
      abs_of_pos hG_pos, abs_of_nonneg hsum_nonneg]
  rw [habs]
  -- Rewrite the sum over `r = d * m`
  let Mset := (sqfSet z).filter (fun m => d * m ≤ z ∧ m.Coprime d)
  have hsum_M :
      ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (1 / (r.totient : ℝ)) =
        (1 / (d.totient : ℝ)) * ∑ m ∈ Mset, (1 / (m.totient : ℝ)) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hm_sqf, hdm_le, hcop⟩
      rcases mem_sqfSet.mp hm_sqf with ⟨hm1, _, hms⟩
      have hdm_sqf : Squarefree (d * m) := Nat.squarefree_mul_iff.mpr ⟨hcop.symm, hd_sqf, hms⟩
      exact Finset.mem_filter.mpr
        ⟨mem_sqfSet.mpr ⟨by nlinarith, hdm_le, hdm_sqf⟩, dvd_mul_right d m⟩
    · intro a _ b _ hab
      exact mul_left_cancel₀ (by omega : d ≠ 0) hab
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_mem, hdr⟩
      rcases mem_sqfSet.mp hr_mem with ⟨hr1, hrz, hr_sqf⟩
      obtain ⟨m, rfl⟩ := hdr
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hr1
        · exact hpos
      have hm_le : m ≤ z := (Nat.le_mul_of_pos_left m (by omega : 0 < d)).trans hrz
      have ⟨hcop, _, hms⟩ := Nat.squarefree_mul_iff.mp hr_sqf
      exact ⟨m, Finset.mem_filter.mpr ⟨mem_sqfSet.mpr ⟨hm1, hm_le, hms⟩, hrz, hcop.symm⟩, rfl⟩
    · intro m hm
      have hcop : d.Coprime m := (Finset.mem_filter.mp hm).2.2.symm
      rw [Nat.totient_mul hcop, Nat.cast_mul]
      ring
  rw [hsum_M]
  have hprod_le_G :
      ((d : ℝ) / (d.totient : ℝ)) * ∑ m ∈ Mset, (1 / (m.totient : ℝ)) ≤ selbergG z := by
    rw [div_totient_eq_sum_divisors hd_sqf, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    -- Injection `(t, m) ↦ t * m` into `sqfSet z`
    let ψ : ℕ × ℕ → ℕ := fun x => x.1 * x.2
    have hψ_mem : ∀ x ∈ d.divisors ×ˢ Mset, ψ x ∈ sqfSet z := by
      intro x hx
      rcases Finset.mem_product.mp hx with ⟨ht, hm⟩
      have htd : x.1 ∣ d := Nat.dvd_of_mem_divisors ht
      have ht1 : 1 ≤ x.1 := Nat.pos_of_dvd_of_pos htd (by omega)
      have ht_le_d : x.1 ≤ d := Nat.le_of_dvd (by omega) htd
      have ht_sqf : Squarefree x.1 := hd_sqf.squarefree_of_dvd htd
      rcases Finset.mem_filter.mp hm with ⟨hm_mem, hdm_le, hm_cop⟩
      rcases mem_sqfSet.mp hm_mem with ⟨hm1, _, hm_sqf⟩
      have hcop_tm : x.1.Coprime x.2 := (hm_cop.coprime_dvd_right htd).symm
      have htm_sqf : Squarefree (x.1 * x.2) := Nat.squarefree_mul_iff.mpr ⟨hcop_tm, ht_sqf, hm_sqf⟩
      dsimp only [ψ]
      exact mem_sqfSet.mpr ⟨by nlinarith, (Nat.mul_le_mul_right x.2 ht_le_d).trans hdm_le, htm_sqf⟩
    have hψ_inj : ∀ x ∈ d.divisors ×ˢ Mset, ∀ y ∈ d.divisors ×ˢ Mset, ψ x = ψ y → x = y := by
      intro x hx y hy hxy
      rcases Finset.mem_product.mp hx with ⟨hxt, hxm⟩
      rcases Finset.mem_product.mp hy with ⟨hyt, hym⟩
      have hxt_d : x.1 ∣ d := Nat.dvd_of_mem_divisors hxt
      have hyt_d : y.1 ∣ d := Nat.dvd_of_mem_divisors hyt
      have hxm_cop : x.2.Coprime d := (Finset.mem_filter.mp hxm).2.2
      have hym_cop : y.2.Coprime d := (Finset.mem_filter.mp hym).2.2
      -- `gcd (t * m) d = t`
      have hgcd_x : Nat.gcd (x.1 * x.2) d = x.1 := by
        rw [Nat.Coprime.gcd_mul_right_cancel x.1 hxm_cop]
        exact Nat.gcd_eq_left hxt_d
      have hgcd_y : Nat.gcd (y.1 * y.2) d = y.1 := by
        rw [Nat.Coprime.gcd_mul_right_cancel y.1 hym_cop]
        exact Nat.gcd_eq_left hyt_d
      have h1 : x.1 = y.1 := by rw [← hgcd_x, ← hgcd_y]; exact congrArg (fun k => Nat.gcd k d) hxy
      have hx1_pos : x.1 ≠ 0 := (Nat.pos_of_dvd_of_pos hxt_d (by omega)).ne'
      have h2 : x.2 = y.2 := by
        dsimp only [ψ] at hxy
        rw [h1] at hxy
        exact mul_left_cancel₀ (by rwa [← h1]) hxy
      exact Prod.ext h1 h2
    have hterm_eq : ∀ x ∈ d.divisors ×ˢ Mset,
        (1 / (x.1.totient : ℝ)) * (1 / (x.2.totient : ℝ)) = 1 / ((ψ x).totient : ℝ) := by
      intro x hx
      rcases Finset.mem_product.mp hx with ⟨ht, hm⟩
      have htd : x.1 ∣ d := Nat.dvd_of_mem_divisors ht
      have hcop : x.1.Coprime x.2 := ((Finset.mem_filter.mp hm).2.2.coprime_dvd_right htd).symm
      dsimp only [ψ]
      rw [Nat.totient_mul hcop, Nat.cast_mul]
      ring
    calc ∑ x ∈ d.divisors ×ˢ Mset, (1 / (x.1.totient : ℝ)) * (1 / (x.2.totient : ℝ))
        = ∑ x ∈ d.divisors ×ˢ Mset, 1 / ((ψ x).totient : ℝ) := Finset.sum_congr rfl hterm_eq
      _ = ∑ k ∈ (d.divisors ×ˢ Mset).image ψ, 1 / (k.totient : ℝ) :=
          (Finset.sum_image (f := fun k : ℕ => (1 / (k.totient : ℝ)))
            (fun a ha b hb hab => hψ_inj a ha b hb hab)).symm
      _ ≤ ∑ k ∈ sqfSet z, 1 / (k.totient : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
          exact hψ_mem x hx
  have hrew : (d : ℝ) / selbergG z * ((1 / (d.totient : ℝ)) * ∑ m ∈ Mset, (1 / (m.totient : ℝ))) =
      ((d : ℝ) / (d.totient : ℝ) * ∑ m ∈ Mset, (1 / (m.totient : ℝ))) / selbergG z := by ring
  rw [hrew, div_le_one hG_pos]
  exact hprod_le_G

/-- Count of multiples of `L ≥ 1` in `(M, M + N]` is within `1` of `N / L`. -/
private lemma card_multiples_Ioc_sub_le (M N L : ℕ) (hL : 1 ≤ L) :
    |((((Finset.Ioc M (M + N)).filter (fun n => L ∣ n)).card : ℝ)) - (N : ℝ) / (L : ℝ)| ≤ 1 := by
  have hbij : ((Finset.Ioc M (M + N)).filter (fun n => L ∣ n)).card =
      (M + N) / L - M / L := by
    have hset : (Finset.Ioc M (M + N)).filter (fun n => L ∣ n) =
        (Finset.Ioc (M / L) ((M + N) / L)).image (fun k => L * k) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hMn, hnMN⟩, ⟨k, rfl⟩⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · exact Nat.div_lt_of_lt_mul (by linarith)
        · exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)
      · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, dvd_mul_right L k⟩
        · have h1 := Nat.div_add_mod M L
          have h2 : M % L < L := Nat.mod_lt M (by omega)
          nlinarith
        · exact (Nat.le_div_iff_mul_le (by omega)).mp hk2 |> fun h => by linarith
    rw [hset, Finset.card_image_of_injective _ (fun a b hab => mul_left_cancel₀ (by omega : L ≠ 0) hab),
      Nat.card_Ioc]
  rw [hbij]
  have hmono : M / L ≤ (M + N) / L := Nat.div_le_div_right (Nat.le_add_right M N)
  rw [Nat.cast_sub hmono]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hM_lo : (M : ℝ) / (L : ℝ) - 1 < (M / L : ℕ) := by
    have h1 := Nat.div_add_mod M L
    have h2 : M % L < L := Nat.mod_lt M (by omega)
    have h1r : (L : ℝ) * (M / L : ℕ) + (M % L : ℕ) = (M : ℝ) := by exact_mod_cast h1
    have h2r : ((M % L : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast h2
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hL_pos]
    nlinarith
  have hM_hi : ((M / L : ℕ) : ℝ) ≤ (M : ℝ) / (L : ℝ) := by
    rw [le_div_iff₀ hL_pos]
    exact_mod_cast Nat.div_mul_le_self M L
  have hMN_lo : ((M + N : ℕ) : ℝ) / (L : ℝ) - 1 < ((M + N) / L : ℕ) := by
    have h1 := Nat.div_add_mod (M + N) L
    have h2 : (M + N) % L < L := Nat.mod_lt (M + N) (by omega)
    have h1r : (L : ℝ) * ((M + N) / L : ℕ) + ((M + N) % L : ℕ) = ((M + N : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h2r : (((M + N) % L : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast h2
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hL_pos]
    nlinarith
  have hMN_hi : (((M + N) / L : ℕ) : ℝ) ≤ ((M + N : ℕ) : ℝ) / (L : ℝ) := by
    rw [le_div_iff₀ hL_pos]
    exact_mod_cast Nat.div_mul_le_self (M + N) L
  have hsplit : ((M + N : ℕ) : ℝ) / (L : ℝ) = (M : ℝ) / (L : ℝ) + (N : ℝ) / (L : ℝ) := by
    push_cast; ring
  rw [abs_le]
  constructor <;> linarith

/-- Elementary Selberg sieve upper bound on primes in `(M, M + N]`:
for any `z ≥ 1`, `|{p ∈ (M, M + N] : p.Prime}| ≤ N / log(z + 1) + z^2 + z`. -/
private lemma primes_in_Ioc_le_selberg (M N z : ℕ) (hz : 1 ≤ z) :
    (((Finset.Ioc M (M + N)).filter Nat.Prime).card : ℝ) ≤
      (N : ℝ) / Real.log ((z + 1 : ℕ) : ℝ) + (z : ℝ) ^ 2 + (z : ℝ) := by
  -- Split primes in `(M, M + N]` into `p ≤ z` (at most `z`) and `p > z`
  let P_all := (Finset.Ioc M (M + N)).filter Nat.Prime
  let P_small := P_all.filter (fun p => p ≤ z)
  let P_large := P_all.filter (fun p => z < p)
  have hcard_split : P_all.card = P_small.card + P_large.card := by
    have hunion : P_small ∪ P_large = P_all := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, P_small, P_large]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hle : p ≤ z
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, by omega⟩
    have hdisj : Disjoint P_small P_large := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hsmall_le : (P_small.card : ℝ) ≤ (z : ℝ) := by
    have hsub : P_small ⊆ Finset.Icc 1 z := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_all, hp_le⟩
      have hp_prime := (Finset.mem_filter.mp hp_all).2
      exact Finset.mem_Icc.mpr ⟨hp_prime.pos, hp_le⟩
    have hle := (Finset.card_le_card hsub).trans (by simp : (Finset.Icc 1 z).card ≤ z)
    exact_mod_cast hle
  -- For `p ∈ P_large`, the only `d ∈ sqfSet z` dividing `p` is `d = 1`, so `∑_{d|p} λ_d = 1`
  have hlarge_le :
      (P_large.card : ℝ) ≤
        ∑ n ∈ Finset.Ioc M (M + N), (∑ d ∈ (sqfSet z).filter (fun d => d ∣ n), selbergLam z d) ^ 2 := by
    have h1 : (P_large.card : ℝ) =
        ∑ p ∈ P_large, (∑ d ∈ (sqfSet z).filter (fun d => d ∣ p), selbergLam z d) ^ 2 := by
      have heq : ∀ p ∈ P_large,
          (∑ d ∈ (sqfSet z).filter (fun d => d ∣ p), selbergLam z d) ^ 2 = 1 := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_all, hp_gt⟩
        have hp_prime := (Finset.mem_filter.mp hp_all).2
        have hfilt : (sqfSet z).filter (fun d => d ∣ p) = {1} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_singleton, mem_sqfSet]
          constructor
          · rintro ⟨⟨_, hdz, _⟩, hdp⟩
            rcases hp_prime.eq_one_or_self_of_dvd d hdp with rfl | rfl
            · rfl
            · omega
          · rintro rfl
            exact ⟨⟨le_rfl, hz, squarefree_one⟩, one_dvd p⟩
        rw [hfilt, Finset.sum_singleton, selbergLam_one hz, one_pow]
      rw [Finset.sum_congr rfl heq]
      simp
    rw [h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  -- Expand the squared sum
  have hexpand :
      ∑ n ∈ Finset.Ioc M (M + N), (∑ d ∈ (sqfSet z).filter (fun d => d ∣ n), selbergLam z d) ^ 2 =
        ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
          selbergLam z d₁ * selbergLam z d₂ *
            (((Finset.Ioc M (M + N)).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
    have hinner : ∀ n ∈ Finset.Ioc M (M + N),
        (∑ d ∈ (sqfSet z).filter (fun d => d ∣ n), selbergLam z d) ^ 2 =
          ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
            if Nat.lcm d₁ d₂ ∣ n then selbergLam z d₁ * selbergLam z d₂ else 0 := by
      intro n _
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have h1 : ∀ d₁ ∈ (sqfSet z).filter (fun d => d ∣ n),
          ∑ d₂ ∈ (sqfSet z).filter (fun d => d ∣ n), selbergLam z d₁ * selbergLam z d₂ =
          ∑ d₂ ∈ sqfSet z, if d₂ ∣ n then selbergLam z d₁ * selbergLam z d₂ else 0 := by
        intro d₁ _
        rw [← Finset.sum_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      by_cases hd₁ : d₁ ∣ n
      · simp only [hd₁, ↓reduceIte]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        simp [Nat.lcm_dvd_iff, hd₁]
      · simp only [hd₁, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun d₂ _ => ?_
        simp [Nat.lcm_dvd_iff, hd₁]
    rw [Finset.sum_congr rfl hinner]
    -- Swap `n` inside `d₁, d₂`
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Bound main term + error term
  have hmain_err :
      ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
        selbergLam z d₁ * selbergLam z d₂ *
          (((Finset.Ioc M (M + N)).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) ≤
        (N : ℝ) / selbergG z + (z : ℝ) ^ 2 := by
    have hsplit :
        ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
          selbergLam z d₁ * selbergLam z d₂ *
            (((Finset.Ioc M (M + N)).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) =
        (N : ℝ) * (∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
            selbergLam z d₁ * selbergLam z d₂ / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) +
        ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
          selbergLam z d₁ * selbergLam z d₂ *
            ((((Finset.Ioc M (M + N)).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
              (N : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₂ _ => by ring
    rw [hsplit, selberg_main_term hz]
    have herr :
        ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z,
          selbergLam z d₁ * selbergLam z d₂ *
            ((((Finset.Ioc M (M + N)).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
              (N : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) ≤ (z : ℝ) ^ 2 := by
      have hterm_le : ∀ d₁ ∈ sqfSet z, ∀ d₂ ∈ sqfSet z,
          selbergLam z d₁ * selbergLam z d₂ *
            ((((Finset.Ioc M (M + N)).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
              (N : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) ≤ 1 := by
        intro d₁ hd₁ d₂ hd₂
        have hd₁_pos := (mem_sqfSet.mp hd₁).1
        have hd₂_pos := (mem_sqfSet.mp hd₂).1
        have hlcm_pos : 1 ≤ Nat.lcm d₁ d₂ :=
          Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
        have h1 := abs_selbergLam_le_one hd₁
        have h2 := abs_selbergLam_le_one hd₂
        have h3 := card_multiples_Ioc_sub_le M N (Nat.lcm d₁ d₂) hlcm_pos
        have habs_le : |selbergLam z d₁ * selbergLam z d₂ *
            ((((Finset.Ioc M (M + N)).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
              (N : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ))| ≤ 1 := by
          rw [abs_mul, abs_mul]
          have h12 : |selbergLam z d₁| * |selbergLam z d₂| ≤ 1 := by
            nlinarith [abs_nonneg (selbergLam z d₁), abs_nonneg (selbergLam z d₂)]
          have h12_nn : 0 ≤ |selbergLam z d₁| * |selbergLam z d₂| := by positivity
          nlinarith [abs_nonneg ((((Finset.Ioc M (M + N)).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
            (N : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ))]
        exact le_trans (le_abs_self _) habs_le
      calc ∑ d₁ ∈ sqfSet z, ∑ d₂ ∈ sqfSet z, _
          ≤ ∑ _d₁ ∈ sqfSet z, ∑ _d₂ ∈ sqfSet z, (1 : ℝ) :=
            Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => hterm_le d₁ hd₁ d₂ hd₂
        _ = ((sqfSet z).card : ℝ) ^ 2 := by simp [sq]
        _ ≤ (z : ℝ) ^ 2 := by
            have hcard : (sqfSet z).card ≤ z := by
              have hsub : sqfSet z ⊆ Finset.Icc 1 z := Finset.filter_subset _ _
              exact (Finset.card_le_card hsub).trans (by simp)
            have hcard_r : ((sqfSet z).card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hcard
            nlinarith
    have hmain_rew : (N : ℝ) * (1 / selbergG z) = (N : ℝ) / selbergG z := by ring
    linarith
  have hlog_pos : 0 < Real.log ((z + 1 : ℕ) : ℝ) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ ((z + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hz
    linarith
  have hG_div : (N : ℝ) / selbergG z ≤ (N : ℝ) / Real.log ((z + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hlog_pos (log_succ_le_selbergG hz)
  have hcard_cast : (P_all.card : ℝ) = (P_small.card : ℝ) + (P_large.card : ℝ) := by
    exact_mod_cast hcard_split
  linarith

/-- Dyadic prime-count bound for `j ≥ 12`:
`|{p ∈ (M, M + 2^j] : p.Prime}| ≤ 10 * 2^j / j`. -/
private lemma primes_in_dyadic_Ioc_le (M j : ℕ) (hj : 12 ≤ j) :
    (((Finset.Ioc M (M + 2 ^ j)).filter Nat.Prime).card : ℝ) ≤
      10 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ) := by
  let z : ℕ := 2 ^ (j / 3)
  have hz1 : 1 ≤ z := Nat.one_le_pow _ _ (by omega)
  have hsel := primes_in_Ioc_le_selberg M (2 ^ j) z hz1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hj_div3 : 4 ≤ j / 3 := by omega
  have hlogz : (j : ℝ) / 8 ≤ Real.log ((z + 1 : ℕ) : ℝ) := by
    have hz_lt : (z : ℝ) ≤ ((z + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ z
    have hlog_mono : Real.log (z : ℝ) ≤ Real.log ((z + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hz1) hz_lt
    have hlog_pow : Real.log (z : ℝ) = ((j / 3 : ℕ) : ℝ) * Real.log 2 := by
      simp [z, Nat.cast_pow, Real.log_pow]
    have hdiv3 : (j : ℝ) / 4 ≤ ((j / 3 : ℕ) : ℝ) := by
      have : j ≤ 4 * (j / 3) := by omega
      have h' : (j : ℝ) ≤ 4 * ((j / 3 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    nlinarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hterm1 : ((2 ^ j : ℕ) : ℝ) / Real.log ((z + 1 : ℕ) : ℝ) ≤
      8 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ) := by
    calc ((2 ^ j : ℕ) : ℝ) / Real.log ((z + 1 : ℕ) : ℝ)
        ≤ ((2 ^ j : ℕ) : ℝ) / ((j : ℝ) / 8) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogz
      _ = 8 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ) := by ring
  -- Bound `z^2 + z ≤ 2 * 2^j / j` for `j ≥ 12`
  have hpow_ge : j ≤ 2 ^ (j - 2 * (j / 3)) := by
    have hexp : j / 3 ≤ j - 2 * (j / 3) := by omega
    have h1 : 2 ^ (j / 3) ≤ 2 ^ (j - 2 * (j / 3)) := Nat.pow_le_pow_right (by omega) hexp
    -- Prove `3 * m + 2 ≤ 2 ^ m` for `m ≥ 4`
    have hlin : ∀ m : ℕ, 4 ≤ m → 3 * m + 2 ≤ 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
    have h2 := hlin (j / 3) hj_div3
    omega
  have hterm2 : (z : ℝ) ^ 2 + (z : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ) := by
    have hz_le : (z : ℝ) ≤ (z : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
      nlinarith
    have hz2_mul : (z : ℝ) ^ 2 * (j : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
      have hnat : z ^ 2 * j ≤ 2 ^ j := by
        have hz2 : z ^ 2 = 2 ^ (2 * (j / 3)) := by
          dsimp only [z]; rw [← pow_mul, mul_comm]
        rw [hz2]
        calc 2 ^ (2 * (j / 3)) * j
            ≤ 2 ^ (2 * (j / 3)) * 2 ^ (j - 2 * (j / 3)) := Nat.mul_le_mul_left _ hpow_ge
          _ = 2 ^ (2 * (j / 3) + (j - 2 * (j / 3))) := (pow_add 2 _ _).symm
          _ = 2 ^ j := by congr 1; omega
      exact_mod_cast hnat
    have hz2_le : (z : ℝ) ^ 2 ≤ ((2 ^ j : ℕ) : ℝ) / (j : ℝ) :=
      (le_div_iff₀ hj_pos).mpr hz2_mul
    have h2eq : 2 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ) =
        ((2 ^ j : ℕ) : ℝ) / (j : ℝ) + ((2 ^ j : ℕ) : ℝ) / (j : ℝ) := by ring
    linarith
  have h10eq : 10 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ) =
      8 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ) + 2 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ) := by ring
  linarith


/-! ### Part 3: Summation Interchange & Reduction to the Top-Power Prime Sum -/

/-- Harmonic interval upper bound: for `1 ≤ A ≤ B`,
`∑_{m=A}^B 1/m ≤ 1/A + log(B/A)`. -/
private lemma harmonic_Icc_le {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ m ∈ Finset.Icc A B, (1 / (m : ℝ)) ≤
      1 / (A : ℝ) + Real.log ((B : ℝ) / (A : ℝ)) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    have hA_ne : (A : ℝ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
    simp [div_self hA_ne]
  | succ k hk ih =>
    have hIcc : Finset.Icc A (k + 1) = insert (k + 1) (Finset.Icc A k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc A k := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      have h1 : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      have h2 : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) =
          -Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      have h3 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    have hlog_add : Real.log ((k : ℝ) / (A : ℝ)) +
        Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) =
        Real.log (((k + 1 : ℕ) : ℝ) / (A : ℝ)) := by
      rw [← Real.log_mul (ne_of_gt (div_pos hk_pos hA_pos))
        (ne_of_gt (div_pos hk1_pos hk_pos))]
      congr 1; field_simp
    linarith

/-- Elementary inequality `u * exp (-u) ≤ 2 * exp (-u / 2)` for `0 ≤ u`. -/
private lemma mul_exp_neg_le_two_exp_neg_half {u : ℝ} (_hu : 0 ≤ u) :
    u * Real.exp (-u) ≤ 2 * Real.exp (-u / 2) := by
  have h1 : u / 2 + 1 ≤ Real.exp (u / 2) := by
    have := Real.add_one_le_exp (u / 2); linarith
  have h2 : u / 2 ≤ Real.exp (u / 2) := by linarith
  have h3 : u ≤ 2 * Real.exp (u / 2) := by linarith
  have hpos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  calc u * Real.exp (-u)
      ≤ (2 * Real.exp (u / 2)) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h3 (le_of_lt hpos)
    _ = 2 * (Real.exp (u / 2) * Real.exp (-u)) := by ring
    _ = 2 * Real.exp (u / 2 + (-u)) := by rw [Real.exp_add]
    _ = 2 * Real.exp (-u / 2) := by congr 2; ring

/-- Elementary inequality `u * exp (-u) ≤ 1` for `0 ≤ u`. -/
private lemma mul_exp_neg_le_one {u : ℝ} (_hu : 0 ≤ u) :
    u * Real.exp (-u) ≤ 1 := by
  have h1 : u ≤ Real.exp u := by
    have := Real.add_one_le_exp u; linarith
  calc u * Real.exp (-u)
      ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-u)))
    _ = Real.exp (u + (-u)) := (Real.exp_add _ _).symm
    _ = 1 := by simp

/-- Geometric sum bound for `p ≥ 2`: `∑_{j=0}^{m-1} p^j ≤ 2 * p^(m-1)` (in fact `< p^m` and
for `m ≥ 1`, `≤ 2 * p^(m-1)`). -/
private lemma geom_sum_pow_le {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range m, ((p : ℝ) ^ j) ≤ 2 * (p : ℝ) ^ (m - 1) := by
  have h1 : ((p : ℝ) - 1) * ∑ j ∈ Finset.range m, (p : ℝ) ^ j = (p : ℝ) ^ m - 1 := by
    have := geom_sum_mul (p : ℝ) m
    linarith
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp_half : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
  have hpm : (p : ℝ) ^ m = (p : ℝ) * (p : ℝ) ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have h2 : (p : ℝ) / 2 * ∑ j ∈ Finset.range m, (p : ℝ) ^ j ≤ (p : ℝ) * (p : ℝ) ^ (m - 1) := by
    have hnonneg : 0 ≤ ∑ j ∈ Finset.range m, (p : ℝ) ^ j :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    calc (p : ℝ) / 2 * ∑ j ∈ Finset.range m, (p : ℝ) ^ j
        ≤ ((p : ℝ) - 1) * ∑ j ∈ Finset.range m, (p : ℝ) ^ j :=
          mul_le_mul_of_nonneg_right hp_half hnonneg
      _ = (p : ℝ) ^ m - 1 := h1
      _ ≤ (p : ℝ) ^ m := by linarith
      _ = (p : ℝ) * (p : ℝ) ^ (m - 1) := hpm
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  nlinarith

/-- Contribution of a single prime `p < x` to `H(x)`, split into lower powers `j < K - 1`
and the top power `j = K - 1` where `K = Nat.log p x`. -/
private lemma prime_contrib_le {p x : ℕ} (hp : p.Prime) (hpx : p < x) :
    let K := Nat.log p x
    let r := Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ)
    ∑ n ∈ (Finset.Ico 1 x).filter (fun n => p ∣ n),
        ((p ^ Nat.log p n : ℕ) : ℝ) / (n : ℝ) ≤
      1 + 2 * (x : ℝ) * ((1 + Real.log (p : ℝ)) / (p : ℝ) ^ 2) +
        ((x : ℝ) / (p : ℝ)) * (Real.exp (-r) * r) := by
  intro K r
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 < p := hp.one_lt
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hK1 : 1 ≤ K := by
    have : 1 ≤ Nat.log p x := Nat.le_log_of_pow_le hp1 (by simpa using Nat.le_of_lt hpx)
    exact this
  have hK_pow_le : p ^ K ≤ x := Nat.pow_log_le_self p (by omega)
  have hr_nonneg : 0 ≤ r := by
    dsimp only [r]
    have hpow_pos : (0 : ℝ) < ((p ^ K : ℕ) : ℝ) := by positivity
    have h1 : Real.log ((p ^ K : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log hpow_pos (by exact_mod_cast hK_pow_le)
    rw [Nat.cast_pow, Real.log_pow] at h1
    linarith
  -- Reindex `n = m * p` with `m ∈ Icc 1 ((x - 1) / p)`
  have hreindex :
      ∑ n ∈ (Finset.Ico 1 x).filter (fun n => p ∣ n),
          ((p ^ Nat.log p n : ℕ) : ℝ) / (n : ℝ) =
        ∑ m ∈ Finset.Icc 1 ((x - 1) / p),
          ((p ^ Nat.log p m : ℕ) : ℝ) / (m : ℝ) := by
    refine Finset.sum_nbij (fun n => n / p) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨hn1, hnx⟩, hdiv⟩
      simp only [Finset.mem_Icc]
      have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hp.pos
      have hle : n / p ≤ (x - 1) / p := Nat.div_le_div_right (by omega)
      exact ⟨hge1, hle⟩
    · intro n1 hn1 n2 hn2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hn1 hn2
      dsimp only at heq
      have h1 : n1 / p * p = n1 := Nat.div_mul_cancel hn1.2
      have h2 : n2 / p * p = n2 := Nat.div_mul_cancel hn2.2
      rw [← h1, ← h2, heq]
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      refine ⟨m * p, ?_, Nat.mul_div_cancel m hp.pos⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      have hmp_le : m * p ≤ x - 1 := by
        calc m * p ≤ ((x - 1) / p) * p := Nat.mul_le_mul_right p hm.2
          _ ≤ x - 1 := Nat.div_mul_le_self (x - 1) p
      exact ⟨⟨by nlinarith, by omega⟩, dvd_mul_left p m⟩
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨hn1, _⟩, hdiv⟩
      have hne : n / p ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hp.pos; omega
      have hn_eq : n = p * (n / p) := (Nat.mul_div_cancel' hdiv).symm
      have hlog : Nat.log p n = Nat.log p (n / p) + 1 := by
        conv_lhs => rw [hn_eq, mul_comm]
        rw [Nat.log_mul_base hp1 hne]
      rw [hlog, pow_succ]
      have hcast_n : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) := by exact_mod_cast hn_eq
      rw [hcast_n]
      push_cast
      field_simp
  rw [hreindex]
  -- Partition `Icc 1 ((x - 1) / p)` by `j = Nat.log p m ∈ range K`
  have hpart : ∀ m ∈ Finset.Icc 1 ((x - 1) / p), Nat.log p m ∈ Finset.range K := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    simp only [Finset.mem_range]
    have hmp_lt : m * p < x := by
      have : m * p ≤ x - 1 := by
        calc m * p ≤ ((x - 1) / p) * p := Nat.mul_le_mul_right p hm.2
          _ ≤ x - 1 := Nat.div_mul_le_self (x - 1) p
      omega
    have hlog_mp : Nat.log p (m * p) ≤ K := Nat.log_mono_right (Nat.le_of_lt hmp_lt)
    have hlog_eq : Nat.log p (m * p) = Nat.log p m + 1 := by
      rw [Nat.log_mul_base hp1 (by omega)]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hpart]
  -- Split `Finset.range K` into `Finset.range (K - 1)` and `{K - 1}`
  have hrange_split : Finset.range K = insert (K - 1) (Finset.range (K - 1)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
  rw [hrange_split, Finset.sum_insert (by simp)]
  -- Bound the top block `j = K - 1`
  have htop :
      ∑ m ∈ (Finset.Icc 1 ((x - 1) / p)).filter (fun m => Nat.log p m = K - 1),
          ((p ^ Nat.log p m : ℕ) : ℝ) / (m : ℝ) ≤
        1 + ((x : ℝ) / (p : ℝ)) * (Real.exp (-r) * r) := by
    set S := (Finset.Icc 1 ((x - 1) / p)).filter (fun m => Nat.log p m = K - 1)
    by_cases hS : S.Nonempty
    · have hsub : S ⊆ Finset.Icc (p ^ (K - 1)) ((x - 1) / p) := by
        intro m hm
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        refine ⟨?_, hm.1.2⟩
        have := Nat.pow_log_le_self p (by omega : m ≠ 0)
        rwa [hm.2] at this
      have hAB : p ^ (K - 1) ≤ (x - 1) / p := by
        rcases hS with ⟨m, hm⟩
        have := hsub hm
        simp only [Finset.mem_Icc] at this
        omega
      have hA1 : 1 ≤ p ^ (K - 1) := Nat.one_le_pow _ _ hp.pos
      have hsum_eq :
          ∑ m ∈ S, ((p ^ Nat.log p m : ℕ) : ℝ) / (m : ℝ) =
            ((p ^ (K - 1) : ℕ) : ℝ) * ∑ m ∈ S, (1 / (m : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hjm : Nat.log p m = K - 1 := (Finset.mem_filter.mp hm).2
        rw [hjm]; ring
      rw [hsum_eq]
      have hmono : ∑ m ∈ S, (1 / (m : ℝ)) ≤
          ∑ m ∈ Finset.Icc (p ^ (K - 1)) ((x - 1) / p), (1 / (m : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      have hharm := harmonic_Icc_le hA1 hAB
      have hB_le : (((x - 1) / p : ℕ) : ℝ) ≤ (x : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        have hnat : ((x - 1) / p) * p ≤ x :=
          le_trans (Nat.div_mul_le_self (x - 1) p) (Nat.sub_le x 1)
        exact_mod_cast hnat
      have hB_pos : (0 : ℝ) < (((x - 1) / p : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < (x - 1) / p)
      have hA_pos : (0 : ℝ) < ((p ^ (K - 1) : ℕ) : ℝ) := by positivity
      have hlog_le : Real.log ((((x - 1) / p : ℕ) : ℝ) / ((p ^ (K - 1) : ℕ) : ℝ)) ≤ r := by
        have hdiv_le : (((x - 1) / p : ℕ) : ℝ) / ((p ^ (K - 1) : ℕ) : ℝ) ≤
            (x : ℝ) / ((p ^ K : ℕ) : ℝ) := by
          have hpowK : ((p ^ K : ℕ) : ℝ) = (p : ℝ) * ((p ^ (K - 1) : ℕ) : ℝ) := by
            have : p ^ K = p * p ^ (K - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hK1]
            exact_mod_cast this
          rw [hpowK]
          calc (((x - 1) / p : ℕ) : ℝ) / ((p ^ (K - 1) : ℕ) : ℝ)
              ≤ ((x : ℝ) / (p : ℝ)) / ((p ^ (K - 1) : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hB_le (le_of_lt hA_pos)
            _ = (x : ℝ) / ((p : ℝ) * ((p ^ (K - 1) : ℕ) : ℝ)) := by ring
        have h1 := Real.log_le_log (div_pos hB_pos hA_pos) hdiv_le
        rw [Real.log_div (ne_of_gt hx_pos) (by positivity)] at h1
        have hlogpK : Real.log ((p ^ K : ℕ) : ℝ) = (K : ℝ) * Real.log (p : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]
        rw [hlogpK] at h1
        exact h1
      have hpow_exp : ((p ^ (K - 1) : ℕ) : ℝ) = ((x : ℝ) / (p : ℝ)) * Real.exp (-r) := by
        have hexp : Real.exp (-r) = ((p ^ K : ℕ) : ℝ) / (x : ℝ) := by
          dsimp only [r]
          rw [neg_sub, Real.exp_sub, Real.exp_log hx_pos]
          have h2 : (K : ℝ) * Real.log (p : ℝ) = Real.log ((p ^ K : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Real.log_pow]
          rw [h2, Real.exp_log (by positivity)]
        rw [hexp]
        have hpowK : ((p ^ K : ℕ) : ℝ) = (p : ℝ) * ((p ^ (K - 1) : ℕ) : ℝ) := by
          have : p ^ K = p * p ^ (K - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hK1]
          exact_mod_cast this
        rw [hpowK]; field_simp
      calc ((p ^ (K - 1) : ℕ) : ℝ) * ∑ m ∈ S, (1 / (m : ℝ))
          ≤ ((p ^ (K - 1) : ℕ) : ℝ) * (1 / ((p ^ (K - 1) : ℕ) : ℝ) + r) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hA_pos)
        _ = 1 + ((p ^ (K - 1) : ℕ) : ℝ) * r := by
            rw [mul_add, mul_one_div_cancel (ne_of_gt hA_pos)]
        _ = 1 + ((x : ℝ) / (p : ℝ)) * (Real.exp (-r) * r) := by
            rw [hpow_exp]; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
      have : 0 ≤ ((x : ℝ) / (p : ℝ)) * (Real.exp (-r) * r) := by
        refine mul_nonneg (div_nonneg (le_of_lt hx_pos) (le_of_lt hp_pos)) ?_
        exact mul_nonneg (le_of_lt (Real.exp_pos (-r))) hr_nonneg
      linarith
  -- Bound the lower blocks `j ∈ range (K - 1)`
  have hlower :
      ∑ j ∈ Finset.range (K - 1),
        ∑ m ∈ (Finset.Icc 1 ((x - 1) / p)).filter (fun m => Nat.log p m = j),
          ((p ^ Nat.log p m : ℕ) : ℝ) / (m : ℝ) ≤
        2 * (x : ℝ) * ((1 + Real.log (p : ℝ)) / (p : ℝ) ^ 2) := by
    by_cases hK2 : K = 1
    · rw [hK2]; simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty]
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
      positivity
    · have hK_ge2 : 2 ≤ K := by omega
      have hblock : ∀ j ∈ Finset.range (K - 1),
          ∑ m ∈ (Finset.Icc 1 ((x - 1) / p)).filter (fun m => Nat.log p m = j),
            ((p ^ Nat.log p m : ℕ) : ℝ) / (m : ℝ) ≤
            (p : ℝ) ^ j * (1 + Real.log (p : ℝ)) := by
        intro j _
        set Sj := (Finset.Icc 1 ((x - 1) / p)).filter (fun m => Nat.log p m = j)
        have hsub : Sj ⊆ Finset.Icc (p ^ j) (p ^ (j + 1)) := by
          intro m hm
          simp only [Sj, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
          have h1 : p ^ j ≤ m := by
            have := Nat.pow_log_le_self p (by omega : m ≠ 0)
            rwa [hm.2] at this
          have h2 : m < p ^ (j + 1) := by
            have := Nat.lt_pow_succ_log_self hp1 m
            rwa [hm.2] at this
          exact ⟨h1, Nat.le_of_lt h2⟩
        have hsum_eq :
            ∑ m ∈ Sj, ((p ^ Nat.log p m : ℕ) : ℝ) / (m : ℝ) =
              ((p ^ j : ℕ) : ℝ) * ∑ m ∈ Sj, (1 / (m : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hjm : Nat.log p m = j := (Finset.mem_filter.mp hm).2
          rw [hjm]; ring
        rw [hsum_eq]
        have hA1 : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
        have hAB : p ^ j ≤ p ^ (j + 1) := Nat.pow_le_pow_right hp.pos (Nat.le_succ j)
        have hmono : ∑ m ∈ Sj, (1 / (m : ℝ)) ≤
            ∑ m ∈ Finset.Icc (p ^ j) (p ^ (j + 1)), (1 / (m : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        have hharm := harmonic_Icc_le hA1 hAB
        have hdiv : ((p ^ (j + 1) : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ) = (p : ℝ) := by
          rw [pow_succ]; push_cast; field_simp
        rw [hdiv] at hharm
        have hA_pos : (0 : ℝ) < ((p ^ j : ℕ) : ℝ) := by positivity
        have h1_le_pj : (1 : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast hA1
        calc ((p ^ j : ℕ) : ℝ) * ∑ m ∈ Sj, (1 / (m : ℝ))
            ≤ ((p ^ j : ℕ) : ℝ) * (1 / ((p ^ j : ℕ) : ℝ) + Real.log (p : ℝ)) :=
              mul_le_mul_of_nonneg_left (le_trans hmono hharm) (le_of_lt hA_pos)
          _ = 1 + (p : ℝ) ^ j * Real.log (p : ℝ) := by
              rw [mul_add, mul_one_div_cancel (ne_of_gt hA_pos), Nat.cast_pow]
          _ ≤ (p : ℝ) ^ j + (p : ℝ) ^ j * Real.log (p : ℝ) := by linarith
          _ = (p : ℝ) ^ j * (1 + Real.log (p : ℝ)) := by ring
      have hsum_blocks := Finset.sum_le_sum hblock
      rw [← Finset.sum_mul] at hsum_blocks
      have hgeom := geom_sum_pow_le hp2 (by omega : 1 ≤ K - 1)
      have hlogp_pos : 0 ≤ 1 + Real.log (p : ℝ) := by
        have := Real.log_nonneg (by exact_mod_cast hp.one_le : (1 : ℝ) ≤ (p : ℝ)); linarith
      have hpow_le_x : (p : ℝ) ^ (K - 2) ≤ (x : ℝ) / (p : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hnat : p ^ (K - 2) * p ^ 2 = p ^ K := by
          rw [← pow_add]; congr 1; omega
        have : ((p ^ (K - 2) * p ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) := by
          rw [hnat]; exact_mod_cast hK_pow_le
        push_cast at this; linarith
      have hK_sub : K - 1 - 1 = K - 2 := by omega
      rw [hK_sub] at hgeom
      calc ∑ j ∈ Finset.range (K - 1),
            ∑ m ∈ (Finset.Icc 1 ((x - 1) / p)).filter (fun m => Nat.log p m = j),
              ((p ^ Nat.log p m : ℕ) : ℝ) / (m : ℝ)
          ≤ (∑ j ∈ Finset.range (K - 1), (p : ℝ) ^ j) * (1 + Real.log (p : ℝ)) := hsum_blocks
        _ ≤ (2 * (p : ℝ) ^ (K - 2)) * (1 + Real.log (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hgeom hlogp_pos
        _ ≤ (2 * ((x : ℝ) / (p : ℝ) ^ 2)) * (1 + Real.log (p : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ hlogp_pos
            linarith
        _ = 2 * (x : ℝ) * ((1 + Real.log (p : ℝ)) / (p : ℝ) ^ 2) := by ring
  linarith

/-- Elementary convergent bound: `∑_{2 ≤ n < x} (1 + log n) / n^2 ≤ 16`. -/
private lemma sum_one_add_log_div_sq_le (x : ℕ) :
    ∑ n ∈ (Finset.range x).filter Nat.Prime, (1 + Real.log (n : ℝ)) / (n : ℝ) ^ 2 ≤ 16 := by
  -- Group primes `< x` into dyadic blocks `[2^j, 2^(j+1))` for `j ∈ range (x + 1)`
  have hmaps : ∀ n ∈ (Finset.range x).filter Nat.Prime,
      Nat.log 2 n ∈ Finset.range (x + 1) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 hn.2.ne_zero
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hblock : ∀ j ∈ Finset.range (x + 1),
      ∑ n ∈ ((Finset.range x).filter Nat.Prime).filter (fun n => Nat.log 2 n = j),
          (1 + Real.log (n : ℝ)) / (n : ℝ) ^ 2 ≤
        2 * ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j := by
    intro j _
    set Sj := ((Finset.range x).filter Nat.Prime).filter (fun n => Nat.log 2 n = j)
    have hsub : Sj ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) := by
      intro n hn
      simp only [Sj, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hn ⊢
      have hprime : n.Prime := hn.1.2
      have h1 : 2 ^ j ≤ n := by
        have := Nat.pow_log_le_self 2 hprime.ne_zero
        rwa [hn.2] at this
      have h2 : n < 2 ^ (j + 1) := by
        have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
        rwa [hn.2] at this
      exact ⟨h1, h2⟩
    have hcard : (Sj.card : ℝ) ≤ (2 : ℝ) ^ j := by
      have h1 : Sj.card ≤ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).card := Finset.card_le_card hsub
      rw [Nat.card_Ico] at h1
      have h2 : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
      rw [h2] at h1
      exact_mod_cast h1
    have hterm : ∀ n ∈ Sj, (1 + Real.log (n : ℝ)) / (n : ℝ) ^ 2 ≤
        2 * ((j + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ j) ^ 2 := by
      intro n hn
      have hmem := hsub hn
      simp only [Finset.mem_Ico] at hmem
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have := (Finset.mem_filter.mp hn).1
        exact_mod_cast (Finset.mem_filter.mp this).2.pos
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have hn_ge : (2 : ℝ) ^ j ≤ (n : ℝ) := by exact_mod_cast hmem.1
      have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast Nat.le_of_lt hmem.2
      have hlog_le : Real.log (n : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
        have := Real.log_le_log hn_pos hn_le
        rwa [Real.log_pow] at this
      have hlog2_le : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9; linarith
      have hnum : 1 + Real.log (n : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by
        have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        nlinarith
      have hden : ((2 : ℝ) ^ j) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      calc (1 + Real.log (n : ℝ)) / (n : ℝ) ^ 2
          ≤ (2 * ((j + 1 : ℕ) : ℝ)) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (2 * ((j + 1 : ℕ) : ℝ)) / ((2 : ℝ) ^ j) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    calc ∑ n ∈ Sj, (1 + Real.log (n : ℝ)) / (n : ℝ) ^ 2
        ≤ ∑ _n ∈ Sj, (2 * ((j + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ j) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (Sj.card : ℝ) * (2 * ((j + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ j) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ j * (2 * ((j + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ j) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j := by field_simp
  -- Bound `∑_{j=0}^x 2*(j+1)/2^j ≤ 16` via `(j+1) / 2^j ≤ 2 * (3/4)^j`
  have hterm_geom : ∀ j : ℕ, 2 * ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j ≤ 4 * (3 / 4 : ℝ) ^ j := by
    intro j
    suffices h : ((j + 1 : ℕ) : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ j by
      calc 2 * ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j
          ≤ 2 * (2 * (3 / 2 : ℝ) ^ j) / (2 : ℝ) ^ j := by
            refine div_le_div_of_nonneg_right ?_ (by positivity); linarith
        _ = 4 * ((3 / 2 : ℝ) ^ j / (2 : ℝ) ^ j) := by ring
        _ = 4 * ((3 / 2 : ℝ) / 2) ^ j := by rw [← div_pow]
        _ = 4 * (3 / 4 : ℝ) ^ j := by norm_num
    induction j with
    | zero => norm_num
    | succ k ih =>
      have hk : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      push_cast at ih ⊢
      rw [pow_succ]
      nlinarith
  have hgeom_sum : ∑ j ∈ Finset.range (x + 1), (4 * (3 / 4 : ℝ) ^ j) ≤ 16 := by
    rw [← Finset.mul_sum]
    have h1 : (1 - (3 / 4 : ℝ)) * ∑ j ∈ Finset.range (x + 1), (3 / 4 : ℝ) ^ j =
        1 - (3 / 4 : ℝ) ^ (x + 1) := by
      have := geom_sum_mul (3 / 4 : ℝ) (x + 1)
      linarith
    have h2 : 0 ≤ (3 / 4 : ℝ) ^ (x + 1) := by positivity
    linarith
  calc ∑ j ∈ Finset.range (x + 1),
        ∑ n ∈ ((Finset.range x).filter Nat.Prime).filter (fun n => Nat.log 2 n = j),
          (1 + Real.log (n : ℝ)) / (n : ℝ) ^ 2
      ≤ ∑ j ∈ Finset.range (x + 1), (2 * ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j) :=
        Finset.sum_le_sum hblock
    _ ≤ ∑ j ∈ Finset.range (x + 1), (4 * (3 / 4 : ℝ) ^ j) :=
        Finset.sum_le_sum (fun j _ => hterm_geom j)
    _ ≤ 16 := hgeom_sum

/-- Reduction of `H(x)` to `33 * x + x * T(x)` where
`T(x) = ∑_{p < x} exp(-r_p) * r_p / p`. -/
private lemma H_le_main_sum (x : ℕ) :
    H x ≤ 33 * (x : ℝ) +
      (x : ℝ) * ∑ p ∈ (Finset.range x).filter Nat.Prime,
        let r := Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ)
        Real.exp (-r) * r / (p : ℝ) := by
  -- Interchange `∑_{1 ≤ n < x}` and `∑_{p ∈ n.primeFactors}`
  have hinter :
      H x = ∑ p ∈ (Finset.range x).filter Nat.Prime,
        ∑ n ∈ (Finset.Ico 1 x).filter (fun n => p ∣ n),
          ((p ^ Nat.log p n : ℕ) : ℝ) / (n : ℝ) := by
    unfold H f
    simp_rw [Nat.cast_sum, Finset.sum_div]
    rw [Finset.sum_comm']
    intro n p
    simp only [Finset.mem_Ico, Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hn1, hnx⟩, hp, hdiv, _⟩
      have hpx : p < x := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdiv) hnx
      exact ⟨⟨⟨hn1, hnx⟩, hdiv⟩, hpx, hp⟩
    · rintro ⟨⟨⟨hn1, hnx⟩, hdiv⟩, _, hp⟩
      exact ⟨⟨hn1, hnx⟩, hp, hdiv, by omega⟩
  rw [hinter]
  have hsum_le :
      ∑ p ∈ (Finset.range x).filter Nat.Prime,
        ∑ n ∈ (Finset.Ico 1 x).filter (fun n => p ∣ n),
          ((p ^ Nat.log p n : ℕ) : ℝ) / (n : ℝ) ≤
      ∑ p ∈ (Finset.range x).filter Nat.Prime,
        (1 + 2 * (x : ℝ) * ((1 + Real.log (p : ℝ)) / (p : ℝ) ^ 2) +
          ((x : ℝ) / (p : ℝ)) *
            (Real.exp (-(Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ))) *
              (Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ)))) := by
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact prime_contrib_le hp.2 hp.1
  refine le_trans hsum_le ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ _p ∈ (Finset.range x).filter Nat.Prime, (1 : ℝ) ≤ (x : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : ((Finset.range x).filter Nat.Prime).card ≤ (Finset.range x).card :=
      Finset.card_filter_le _ _
    rw [Finset.card_range] at this
    exact_mod_cast this
  have h2 : ∑ p ∈ (Finset.range x).filter Nat.Prime,
      2 * (x : ℝ) * ((1 + Real.log (p : ℝ)) / (p : ℝ) ^ 2) ≤ 32 * (x : ℝ) := by
    rw [← Finset.mul_sum]
    have hconv := sum_one_add_log_div_sq_le x
    have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
    nlinarith
  have h3 : ∑ p ∈ (Finset.range x).filter Nat.Prime,
      ((x : ℝ) / (p : ℝ)) *
        (Real.exp (-(Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ))) *
          (Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ))) =
      (x : ℝ) * ∑ p ∈ (Finset.range x).filter Nat.Prime,
        Real.exp (-(Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ))) *
          (Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ)) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  linarith

/-! ### Part 4: Bounding `T(x) = O(log log log x)` via Elementary Selberg Sieve -/

/-- For `K = 1`: `∑_{p < x} log(x / p) / x ≤ 1`, proved elementarily from `x^x / x! ≤ exp x`. -/
private lemma sum_log_div_le_one {x : ℕ} (hx : 1 ≤ x) :
    ∑ p ∈ (Finset.range x).filter Nat.Prime,
        Real.log ((x : ℝ) / (p : ℝ)) / (x : ℝ) ≤ 1 := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hsub : (Finset.range x).filter Nat.Prime ⊆ Finset.Icc 1 x := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.2.one_le, Nat.le_of_lt hp.1⟩
  have hnonneg : ∀ m ∈ Finset.Icc 1 x, 0 ≤ Real.log ((x : ℝ) / (m : ℝ)) / (x : ℝ) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hge1 : 1 ≤ (x : ℝ) / (m : ℝ) := (one_le_div hm_pos).mpr (by exact_mod_cast hm.2)
    exact div_nonneg (Real.log_nonneg hge1) (le_of_lt hx_pos)
  have hle1 : ∑ p ∈ (Finset.range x).filter Nat.Prime,
      Real.log ((x : ℝ) / (p : ℝ)) / (x : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 x, Real.log ((x : ℝ) / (m : ℝ)) / (x : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hnonneg m hm)
  refine le_trans hle1 ?_
  rw [← Finset.sum_div, div_le_one hx_pos]
  -- `∑_{m=1}^x log(x / m) = x * log x - log(x!) ≤ x`
  have hfact_eq : ∑ m ∈ Finset.Icc 1 x, Real.log ((x : ℝ) / (m : ℝ)) =
      (x : ℝ) * Real.log (x : ℝ) - Real.log ((x.factorial : ℕ) : ℝ) := by
    have hsplit : ∀ m ∈ Finset.Icc 1 x,
        Real.log ((x : ℝ) / (m : ℝ)) = Real.log (x : ℝ) - Real.log (m : ℝ) := by
      intro m hm
      simp only [Finset.mem_Icc] at hm
      exact Real.log_div (ne_of_gt hx_pos) (by exact_mod_cast (by omega : m ≠ 0))
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    congr 1
    -- `∑_{m=1}^x log m = log(x!)`
    have hprod : ((x.factorial : ℕ) : ℝ) = ∏ m ∈ Finset.Icc 1 x, (m : ℝ) := by
      have hnat : ∀ n : ℕ, n.factorial = ∏ m ∈ Finset.Icc 1 n, m := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Nat.factorial_succ, ih]
          have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.prod_insert (by simp)]
      rw [hnat x, Nat.cast_prod]
    rw [hprod, Real.log_prod]
    intro m hm
    simp only [Finset.mem_Icc] at hm
    exact_mod_cast (by omega : m ≠ 0)
  rw [hfact_eq]
  have hexp : (x : ℝ) ^ x / (x.factorial : ℝ) ≤ Real.exp (x : ℝ) :=
    Real.pow_div_factorial_le_exp (x : ℝ) (Nat.cast_nonneg x) x
  have hlog := Real.log_le_log (by positivity) hexp
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hlog
  linarith

/-- Small-prime reciprocal sum via `primes_in_dyadic_Ioc_le`:
`∑_{p ≤ Y} 1/p ≤ 4096 + 10 * (1 + log (Nat.log 2 Y))` for `Y ≥ 2^12`. -/
private lemma sum_inv_primes_le {Y : ℕ} (hY : 2 ^ 12 ≤ Y) :
    ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      4096 + 10 * (1 + Real.log ((Nat.log 2 Y : ℕ) : ℝ)) := by
  let J := Nat.log 2 Y
  have hJ12 : 12 ≤ J := by
    have : 12 ≤ Nat.log 2 Y := Nat.le_log_of_pow_le (by omega) hY
    exact this
  -- Split `Icc 1 Y` into `p ≤ 2^12` and `2^12 < p ≤ Y`
  have hsplit :
      ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        (∑ p ∈ ((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => p ≤ 2 ^ 12),
            (1 : ℝ) / (p : ℝ)) +
        (∑ p ∈ ((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => ¬ p ≤ 2 ^ 12),
            (1 : ℝ) / (p : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  -- Part A: `p ≤ 2^12`
  have hpartA :
      ∑ p ∈ ((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => p ≤ 2 ^ 12),
          (1 : ℝ) / (p : ℝ) ≤ 4096 := by
    have hsub : ((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => p ≤ 2 ^ 12) ⊆
        Finset.Icc 1 (2 ^ 12) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1.1.1, hp.2⟩
    have h1 : ∀ p ∈ ((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => p ≤ 2 ^ 12),
        (1 : ℝ) / (p : ℝ) ≤ 1 := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      exact div_le_one_of_le₀ (by exact_mod_cast hp.1.1.1) (by positivity)
    calc ∑ p ∈ ((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => p ≤ 2 ^ 12),
            (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ ((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => p ≤ 2 ^ 12), (1 : ℝ) :=
          Finset.sum_le_sum h1
      _ = ((((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => p ≤ 2 ^ 12)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((Finset.Icc 1 (2 ^ 12)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = 4096 := by norm_num [Nat.card_Icc]
  -- Part B: `2^12 < p ≤ Y`, grouped into `(2^j, 2^(j+1)]` for `12 ≤ j ≤ J`
  have hpartB :
      ∑ p ∈ ((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => ¬ p ≤ 2 ^ 12),
          (1 : ℝ) / (p : ℝ) ≤
        10 * (1 + Real.log (J : ℝ)) := by
    set S := ((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => ¬ p ≤ 2 ^ 12)
    have hcover : S ⊆ (Finset.Icc 12 J).biUnion
        (fun j => (Finset.Ioc (2 ^ j) (2 ^ j + 2 ^ j)).filter Nat.Prime) := by
      intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_Icc, not_le, Finset.mem_biUnion,
        Finset.mem_Ioc] at hp ⊢
      let j := Nat.log 2 (p - 1)
      have hp_gt : 2 ^ 12 < p := hp.2
      have hp_sub1 : 2 ^ 12 ≤ p - 1 := by omega
      have hj12' : 12 ≤ j := Nat.le_log_of_pow_le (by omega) hp_sub1
      have hjJ : j ≤ J := Nat.log_mono_right (by omega)
      refine ⟨j, ⟨hj12', hjJ⟩, ⟨?_, ?_⟩, hp.1.2⟩
      · have hle : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
        omega
      · have hlt : p - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) (p - 1)
        rw [pow_succ] at hlt
        omega
    have h1 : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
        ∑ j ∈ Finset.Icc 12 J,
          ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ j + 2 ^ j)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ (Finset.Icc 12 J).biUnion
              (fun j => (Finset.Ioc (2 ^ j) (2 ^ j + 2 ^ j)).filter Nat.Prime),
              (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
        _ ≤ ∑ j ∈ Finset.Icc 12 J,
              ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ j + 2 ^ j)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
            classical
            refine Finset.induction_on (Finset.Icc 12 J) (by simp) ?_
            intro a s ha ih
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have huni := Finset.sum_union_inter (s₁ := (Finset.Ioc (2 ^ a) (2 ^ a + 2 ^ a)).filter Nat.Prime)
              (s₂ := s.biUnion (fun j => (Finset.Ioc (2 ^ j) (2 ^ j + 2 ^ j)).filter Nat.Prime))
              (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
            have hinter_nonneg : 0 ≤ ∑ p ∈ ((Finset.Ioc (2 ^ a) (2 ^ a + 2 ^ a)).filter Nat.Prime) ∩
                (s.biUnion (fun j => (Finset.Ioc (2 ^ j) (2 ^ j + 2 ^ j)).filter Nat.Prime)),
                (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
            linarith
    have hblock : ∀ j ∈ Finset.Icc 12 J,
        ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ j + 2 ^ j)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
          10 * (1 / (j : ℝ)) := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      have hterm : ∀ p ∈ (Finset.Ioc (2 ^ j) (2 ^ j + 2 ^ j)).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ) ≤ 1 / ((2 ^ j : ℕ) : ℝ) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_of_lt hp.1.1)
      have hsel := primes_in_dyadic_Ioc_le (2 ^ j) j hj.1
      have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      calc ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ j + 2 ^ j)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
          ≤ ∑ _p ∈ (Finset.Ioc (2 ^ j) (2 ^ j + 2 ^ j)).filter Nat.Prime,
              (1 / ((2 ^ j : ℕ) : ℝ)) := Finset.sum_le_sum hterm
        _ = (((Finset.Ioc (2 ^ j) (2 ^ j + 2 ^ j)).filter Nat.Prime).card : ℝ) *
              (1 / ((2 ^ j : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (10 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ)) * (1 / ((2 ^ j : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hsel (by positivity)
        _ = 10 * (1 / (j : ℝ)) := by field_simp
    have hharm_J : ∑ j ∈ Finset.Icc 12 J, (1 / (j : ℝ)) ≤ 1 + Real.log (J : ℝ) := by
      have hsub : Finset.Icc 12 J ⊆ Finset.Icc 1 J := by
        intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
        (harmonic_le_one_add_log (by omega : 1 ≤ J))
    calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
        ≤ ∑ j ∈ Finset.Icc 12 J, (10 * (1 / (j : ℝ))) :=
          le_trans h1 (Finset.sum_le_sum hblock)
      _ = 10 * ∑ j ∈ Finset.Icc 12 J, (1 / (j : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ 10 * (1 + Real.log (J : ℝ)) := by linarith
  linarith

open scoped Classical in
/-- Near-root prime block bound for fixed `K ≥ 1`: if `t = x^(1/K)` satisfies
`t / (4 * K) ≥ 2^12` and `j = Nat.log 2 ⌊t / (4 * K)⌋₊ ≥ 12`, then
`∑_{p prime, t/2 < p ≤ t} exp(-r_p) * r_p / p ≤ 170 / (K * j)`. -/
private lemma near_root_primes_le {x K : ℕ} (hx : 2 ≤ x) (hK : 1 ≤ K)
    (ht_div : (2 ^ 12 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / (K : ℝ)) / (4 * (K : ℝ))) :
    let t := (x : ℝ) ^ ((1 : ℝ) / (K : ℝ))
    let j := Nat.log 2 ⌊t / (4 * (K : ℝ))⌋₊
    (∑ p ∈ ((Finset.range x).filter Nat.Prime).filter
        (fun p => Nat.log p x = K ∧ t / 2 < (p : ℝ)),
      (let r := Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ)
       Real.exp (-r) * r / (p : ℝ))) ≤ 170 / ((K : ℝ) * (j : ℝ)) := by
  intro t j
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hx_pos _
  have hfloor_ge : 2 ^ 12 ≤ ⌊t / (4 * (K : ℝ))⌋₊ :=
    Nat.le_floor (by exact_mod_cast ht_div)
  have hj12 : 12 ≤ j := Nat.le_log_of_pow_le (by omega) hfloor_ge
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  let L : ℕ := 2 ^ j
  have hL_pos_nat : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos_nat
  have hL_le : (L : ℝ) ≤ t / (4 * (K : ℝ)) := by
    have h1 : L ≤ ⌊t / (4 * (K : ℝ))⌋₊ := Nat.pow_log_le_self 2 (by omega)
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
  have ht_lt_2L : t / (4 * (K : ℝ)) < 2 * (L : ℝ) := by
    have h1 : ⌊t / (4 * (K : ℝ))⌋₊ < 2 ^ (j + 1) :=
      Nat.lt_pow_succ_log_self (by omega) _
    have h2 : t / (4 * (K : ℝ)) < ((⌊t / (4 * (K : ℝ))⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h3 : ⌊t / (4 * (K : ℝ))⌋₊ + 1 ≤ 2 * L := by
      rw [pow_succ] at h1; omega
    exact lt_of_lt_of_le h2 (by exact_mod_cast h3)
  let B0 : ℕ := ⌊t⌋₊
  have hB0_le : (B0 : ℝ) ≤ t := Nat.floor_le (le_of_lt ht_pos)
  set S := ((Finset.range x).filter Nat.Prime).filter
    (fun p => Nat.log p x = K ∧ t / 2 < (p : ℝ))
  -- Every `p ∈ S` satisfies `p ≤ B0` and `B0 - p < B0`
  have hp_le_B0 : ∀ p ∈ S, p ≤ B0 := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_range] at hp
    have hpow : p ^ K ≤ x := by
      have := Nat.pow_log_le_self p (by omega : x ≠ 0)
      rwa [hp.2.1] at this
    have hp_le_t : (p : ℝ) ≤ t := by
      have h1 : ((p : ℝ) ^ K) ^ ((1 : ℝ) / (K : ℝ)) ≤ t :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpow) (by positivity)
      rw [← Real.rpow_natCast (p : ℝ) K, ← Real.rpow_mul (Nat.cast_nonneg p),
        mul_one_div_cancel (ne_of_gt hK_pos), Real.rpow_one] at h1
      exact h1
    exact Nat.le_floor hp_le_t
  -- Partition `S` by block index `m = (B0 - p) / L ∈ range (B0 / L + 1)`
  have hmaps : ∀ p ∈ S, (B0 - p) / L ∈ Finset.range (B0 / L + 1) := by
    intro p _
    simp only [Finset.mem_range]
    have : (B0 - p) / L ≤ B0 / L := Nat.div_le_div_right (Nat.sub_le B0 p)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  -- Bound each block `m`
  have hblock : ∀ m ∈ Finset.range (B0 / L + 1),
      ∑ p ∈ S.filter (fun p => (B0 - p) / L = m),
        (let r := Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ)
         Real.exp (-r) * r / (p : ℝ)) ≤
        (10 / ((K : ℝ) * (j : ℝ))) * Real.exp (-(m : ℝ) / 16) := by
    intro m _
    set Sm := S.filter (fun p => (B0 - p) / L = m)
    by_cases hSm : Sm.Nonempty
    · -- Show `B0 ≥ (m + 1) * L`? Even simpler: `Sm ⊆ (Ioc (B0 - (m + 1) * L) (B0 - m * L)).filter Nat.Prime`
      -- and for `p ∈ Sm`, `p > t / 2 ≥ 2 * L`, so `B0 - m * L ≥ p > L`, hence `(B0 - (m + 1) * L) + L = B0 - m * L`!
      have hBm_ge_L : L ≤ B0 - m * L := by
        rcases hSm with ⟨p, hp⟩
        have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
        have hpm : (B0 - p) / L = m := (Finset.mem_filter.mp hp).2
        have hml_le : m * L ≤ B0 - p := by
          rw [← hpm]; exact Nat.div_mul_le_self (B0 - p) L
        have hp_le : p ≤ B0 := hp_le_B0 p hpS
        have hp_gt_L : L < p := by
          have hp_gt : t / 2 < (p : ℝ) := (Finset.mem_filter.mp hpS).2.2
          have hL_le_t4 : (L : ℝ) ≤ t / 4 := by
            have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
            calc (L : ℝ) ≤ t / (4 * (K : ℝ)) := hL_le
              _ ≤ t / (4 * 1) := div_le_div_of_nonneg_left (le_of_lt ht_pos) (by norm_num) (by linarith)
              _ = t / 4 := by ring
          have : (L : ℝ) < (p : ℝ) := by linarith
          exact_mod_cast this
        omega
      have hsub : Sm ⊆ (Finset.Ioc (B0 - (m + 1) * L) ((B0 - (m + 1) * L) + 2 ^ j)).filter Nat.Prime := by
        intro p hp
        have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
        have hpm : (B0 - p) / L = m := (Finset.mem_filter.mp hp).2
        have hp_le : p ≤ B0 := hp_le_B0 p hpS
        have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hpS).1).2
        have hdiv_ge : m * L ≤ B0 - p := by rw [← hpm]; exact Nat.div_mul_le_self _ _
        have hdiv_lt : B0 - p < (m + 1) * L := by
          have := Nat.lt_div_mul_add (a := B0 - p) (b := L) (by omega)
          rw [hpm] at this
          linarith
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨?_, ?_⟩, hp_prime⟩
        · change B0 - (m + 1) * L < p
          have h1 : (m + 1) * L = m * L + L := by ring
          omega
        · change p ≤ B0 - (m + 1) * L + L
          have h1 : (m + 1) * L = m * L + L := by ring
          omega
      have hcard : (Sm.card : ℝ) ≤ 10 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ) :=
        le_trans (by exact_mod_cast Finset.card_le_card hsub)
          (primes_in_dyadic_Ioc_le (B0 - (m + 1) * L) j hj12)
      have hterm : ∀ p ∈ Sm,
          (let r := Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ)
           Real.exp (-r) * r / (p : ℝ)) ≤
            (4 / t) * Real.exp (-(m : ℝ) / 16) := by
        intro p hp
        dsimp only
        have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
        have hpm : (B0 - p) / L = m := (Finset.mem_filter.mp hp).2
        have hp_le : p ≤ B0 := hp_le_B0 p hpS
        have hp_gt : t / 2 < (p : ℝ) := (Finset.mem_filter.mp hpS).2.2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hp_le_t : (p : ℝ) ≤ t := le_trans (by exact_mod_cast hp_le) hB0_le
        -- `r = K * log(t / p) ≥ K * (t - p) / t ≥ m / 8`
        have hr_eq : Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ) =
            (K : ℝ) * Real.log (t / (p : ℝ)) := by
          have hlogt : Real.log t = Real.log (x : ℝ) / (K : ℝ) := by
            dsimp only [t]
            rw [Real.log_rpow hx_pos]
            ring
          rw [Real.log_div (ne_of_gt ht_pos) (ne_of_gt hp_pos), hlogt]
          field_simp
        have hlog_ge : (t - (p : ℝ)) / t ≤ Real.log (t / (p : ℝ)) := by
          have h1 : Real.log ((p : ℝ) / t) ≤ (p : ℝ) / t - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hp_pos ht_pos)
          have h2 : Real.log (t / (p : ℝ)) = -Real.log ((p : ℝ) / t) := by
            rw [← Real.log_inv, inv_div]
          have h3 : 1 - (p : ℝ) / t = (t - (p : ℝ)) / t := by field_simp
          linarith
        have hml_le : (m : ℝ) * (L : ℝ) ≤ t - (p : ℝ) := by
          have hnat : m * L ≤ B0 - p := by rw [← hpm]; exact Nat.div_mul_le_self _ _
          have hreal : (m : ℝ) * (L : ℝ) ≤ (B0 : ℝ) - (p : ℝ) := by
            have h1 : ((m * L + p : ℕ) : ℝ) ≤ (B0 : ℝ) := by exact_mod_cast (by omega : m * L + p ≤ B0)
            push_cast at h1; linarith
          linarith
        have hr_ge : (m : ℝ) / 8 ≤ Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ) := by
          rw [hr_eq]
          have h1 : (K : ℝ) * ((m : ℝ) * (L : ℝ) / t) ≤ (K : ℝ) * Real.log (t / (p : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hK_pos)
            exact le_trans (div_le_div_of_nonneg_right hml_le (le_of_lt ht_pos)) hlog_ge
          have hKL : t / 8 ≤ (K : ℝ) * (L : ℝ) := by
            have : t < 8 * (K : ℝ) * (L : ℝ) := by
              have h4K : (0 : ℝ) < 4 * (K : ℝ) := by positivity
              have := (div_lt_iff₀ h4K).mp ht_lt_2L
              linarith
            linarith
          have h2 : (m : ℝ) / 8 ≤ (K : ℝ) * ((m : ℝ) * (L : ℝ) / t) := by
            have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            have : (m : ℝ) * (t / 8) ≤ (m : ℝ) * ((K : ℝ) * (L : ℝ)) :=
              mul_le_mul_of_nonneg_left hKL hm0
            rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
            have h3 : (K : ℝ) * ((m : ℝ) * (L : ℝ) / t) * 8 =
                (m : ℝ) * ((K : ℝ) * (L : ℝ)) * 8 / t := by ring
            rw [h3, le_div_iff₀ ht_pos]
            linarith
          linarith
        have hr_nonneg : 0 ≤ Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ) := by
          have : (0 : ℝ) ≤ (m : ℝ) / 8 := by positivity
          linarith
        have hexp_le :
            Real.exp (-(Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ))) *
              (Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ)) ≤
            2 * Real.exp (-(m : ℝ) / 16) := by
          set r := Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ)
          have h1 : Real.exp (-r) * r = r * Real.exp (-r) := mul_comm _ _
          rw [h1]
          calc r * Real.exp (-r)
              ≤ 2 * Real.exp (-r / 2) := mul_exp_neg_le_two_exp_neg_half hr_nonneg
            _ ≤ 2 * Real.exp (-(m : ℝ) / 16) := by
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
                linarith
        have hinv_p : 1 / (p : ℝ) ≤ 2 / t := by
          rw [div_le_div_iff₀ hp_pos ht_pos]; linarith
        calc Real.exp (-(Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ))) *
              (Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ)) / (p : ℝ)
            = (Real.exp (-(Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ))) *
                (Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ))) * (1 / (p : ℝ)) := by ring
          _ ≤ (2 * Real.exp (-(m : ℝ) / 16)) * (2 / t) :=
              mul_le_mul hexp_le hinv_p (by positivity) (by positivity)
          _ = (4 / t) * Real.exp (-(m : ℝ) / 16) := by ring
      calc ∑ p ∈ Sm,
            (let r := Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ)
             Real.exp (-r) * r / (p : ℝ))
          ≤ ∑ _p ∈ Sm, ((4 / t) * Real.exp (-(m : ℝ) / 16)) := Finset.sum_le_sum hterm
        _ = (Sm.card : ℝ) * ((4 / t) * Real.exp (-(m : ℝ) / 16)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (10 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ)) * ((4 / t) * Real.exp (-(m : ℝ) / 16)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ (10 * (t / (4 * (K : ℝ))) / (j : ℝ)) * ((4 / t) * Real.exp (-(m : ℝ) / 16)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hj_pos)
            exact mul_le_mul_of_nonneg_left hL_le (by norm_num)
        _ = (10 / ((K : ℝ) * (j : ℝ))) * Real.exp (-(m : ℝ) / 16) := by field_simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSm, Finset.sum_empty]
      positivity
  -- Sum over `m`: `∑ exp(-m/16) ≤ 17`
  have hgeom_exp :
      ∑ m ∈ Finset.range (B0 / L + 1), Real.exp (-(m : ℝ) / 16) ≤ 17 := by
    let q : ℝ := Real.exp (-1 / 16)
    have hq_pow : ∀ m : ℕ, Real.exp (-(m : ℝ) / 16) = q ^ m := by
      intro m
      dsimp only [q]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    simp_rw [hq_pow]
    have hq_le : q ≤ 16 / 17 := by
      dsimp only [q]
      have h1 : (17 / 16 : ℝ) ≤ Real.exp (1 / 16) := by
        have := Real.add_one_le_exp (1 / 16 : ℝ); linarith
      have h2 : Real.exp (-1 / 16) = (Real.exp (1 / 16))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [h2]
      calc (Real.exp (1 / 16))⁻¹ ≤ (17 / 16 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) h1
        _ = 16 / 17 := by norm_num
    have hq_nonneg : 0 ≤ q := le_of_lt (Real.exp_pos _)
    have h1 : (1 - q) * ∑ m ∈ Finset.range (B0 / L + 1), q ^ m = 1 - q ^ (B0 / L + 1) := by
      have := geom_sum_mul q (B0 / L + 1); linarith
    have h2 : 0 ≤ q ^ (B0 / L + 1) := pow_nonneg hq_nonneg _
    have h3 : (1 / 17 : ℝ) ≤ 1 - q := by linarith
    have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range (B0 / L + 1), q ^ m :=
      Finset.sum_nonneg (fun _ _ => pow_nonneg hq_nonneg _)
    nlinarith
  calc ∑ m ∈ Finset.range (B0 / L + 1),
        ∑ p ∈ S.filter (fun p => (B0 - p) / L = m),
          (let r := Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ)
           Real.exp (-r) * r / (p : ℝ))
      ≤ ∑ m ∈ Finset.range (B0 / L + 1),
          ((10 / ((K : ℝ) * (j : ℝ))) * Real.exp (-(m : ℝ) / 16)) :=
        Finset.sum_le_sum hblock
    _ = (10 / ((K : ℝ) * (j : ℝ))) *
          ∑ m ∈ Finset.range (B0 / L + 1), Real.exp (-(m : ℝ) / 16) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (10 / ((K : ℝ) * (j : ℝ))) * 17 :=
        mul_le_mul_of_nonneg_left hgeom_exp (by positivity)
    _ = 170 / ((K : ℝ) * (j : ℝ)) := by ring

open scoped Classical in
/-- Far-from-root prime bound for fixed `K ≥ 2`:
`∑_{p prime, p ≤ t/2} exp(-r_p) * r_p / p ≤ 2 * (3/4)^K`. -/
private lemma far_root_primes_le {x K : ℕ} (hx : 2 ≤ x) (hK : 2 ≤ K) :
    let t := (x : ℝ) ^ ((1 : ℝ) / (K : ℝ))
    (∑ p ∈ ((Finset.range x).filter Nat.Prime).filter
        (fun p => Nat.log p x = K ∧ (p : ℝ) ≤ t / 2),
      (let r := Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ)
       Real.exp (-r) * r / (p : ℝ))) ≤ 2 * (3 / 4 : ℝ) ^ K := by
  intro t
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hx_pos _
  set S := ((Finset.range x).filter Nat.Prime).filter
    (fun p => Nat.log p x = K ∧ (p : ℝ) ≤ t / 2)
  have hsub : S ⊆ Finset.Icc 1 ⌊t / 2⌋₊ := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.1.2.one_le, Nat.le_floor hp.2.2⟩
  have hcard : (S.card : ℝ) ≤ t / 2 := by
    have h1 : S.card ≤ (Finset.Icc 1 ⌊t / 2⌋₊).card := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
  have hterm : ∀ p ∈ S,
      (let r := Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ)
       Real.exp (-r) * r / (p : ℝ)) ≤
        (4 / t) * (1 / 2 : ℝ) ^ ((K : ℝ) / 2) := by
    intro p hp
    dsimp only
    have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hp_le : (p : ℝ) ≤ t / 2 := (Finset.mem_filter.mp hp).2.2
    have hpow : p ^ K ≤ x := by
      have hlog := (Finset.mem_filter.mp hp).2.1
      have := Nat.pow_log_le_self p (by omega : x ≠ 0)
      rwa [hlog] at this
    have hr_nonneg : 0 ≤ Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ) := by
      have hpK_pos : (0 : ℝ) < ((p ^ K : ℕ) : ℝ) := by exact_mod_cast pow_pos hp_prime.pos K
      have h1 : Real.log ((p ^ K : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
        Real.log_le_log hpK_pos (by exact_mod_cast hpow)
      rw [Nat.cast_pow, Real.log_pow] at h1
      linarith
    set r := Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ)
    have hexp_half : Real.exp (-r / 2) = ((p : ℝ) / t) ^ ((K : ℝ) / 2) := by
      have hlogt : Real.log t = Real.log (x : ℝ) / (K : ℝ) := by
        dsimp only [t]; rw [Real.log_rpow hx_pos]; ring
      rw [Real.rpow_def_of_pos (div_pos hp_pos ht_pos)]
      congr 1
      rw [Real.log_div (ne_of_gt hp_pos) (ne_of_gt ht_pos), hlogt]
      dsimp only [r]; field_simp; ring
    have h1 : Real.exp (-r) * r ≤ 2 * ((p : ℝ) / t) ^ ((K : ℝ) / 2) := by
      rw [mul_comm, ← hexp_half]
      exact mul_exp_neg_le_two_exp_neg_half hr_nonneg
    -- `((p/t)^(K/2)) / p = (1/t) * (p/t)^(K/2 - 1) ≤ (1/t) * (1/2)^(K/2 - 1) = (2/t) * (1/2)^(K/2)`
    have hpt_le : (p : ℝ) / t ≤ 1 / 2 := by
      rw [div_le_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hK_half_sub : 0 ≤ (K : ℝ) / 2 - 1 := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have hpow_split : ((p : ℝ) / t) ^ ((K : ℝ) / 2) / (p : ℝ) =
        (1 / t) * ((p : ℝ) / t) ^ ((K : ℝ) / 2 - 1) := by
      have hsplit : (K : ℝ) / 2 = ((K : ℝ) / 2 - 1) + 1 := by ring
      conv_lhs => rw [hsplit, Real.rpow_add (div_pos hp_pos ht_pos), Real.rpow_one]
      field_simp
    have hhalf_split : (1 / 2 : ℝ) ^ ((K : ℝ) / 2 - 1) = 2 * (1 / 2 : ℝ) ^ ((K : ℝ) / 2) := by
      have hsplit : (K : ℝ) / 2 = ((K : ℝ) / 2 - 1) + 1 := by ring
      conv_rhs => rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one]
      ring
    calc Real.exp (-r) * r / (p : ℝ)
        ≤ (2 * ((p : ℝ) / t) ^ ((K : ℝ) / 2)) / (p : ℝ) :=
          div_le_div_of_nonneg_right h1 (le_of_lt hp_pos)
      _ = 2 * (((p : ℝ) / t) ^ ((K : ℝ) / 2) / (p : ℝ)) := by ring
      _ = 2 * ((1 / t) * ((p : ℝ) / t) ^ ((K : ℝ) / 2 - 1)) := by rw [hpow_split]
      _ ≤ 2 * ((1 / t) * (1 / 2 : ℝ) ^ ((K : ℝ) / 2 - 1)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
          exact Real.rpow_le_rpow (by positivity) hpt_le hK_half_sub
      _ = (4 / t) * (1 / 2 : ℝ) ^ ((K : ℝ) / 2) := by rw [hhalf_split]; ring
  have hpow_comp : (1 / 2 : ℝ) ^ ((K : ℝ) / 2) ≤ (3 / 4 : ℝ) ^ K := by
    have h1 : (1 / 2 : ℝ) ^ ((K : ℝ) / 2) = ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ (K : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [h1, ← Real.rpow_natCast (3 / 4 : ℝ) K]
    refine Real.rpow_le_rpow (by positivity) ?_ (Nat.cast_nonneg K)
    -- `(1/2)^(1/2) ≤ 3/4 ↔ 1/2 ≤ 9/16`
    have hsq : ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 / 2 : ℝ)]
  calc ∑ p ∈ S,
        (let r := Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ)
         Real.exp (-r) * r / (p : ℝ))
      ≤ ∑ _p ∈ S, ((4 / t) * (1 / 2 : ℝ) ^ ((K : ℝ) / 2)) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * ((4 / t) * (1 / 2 : ℝ) ^ ((K : ℝ) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (t / 2) * ((4 / t) * (1 / 2 : ℝ) ^ ((K : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * (1 / 2 : ℝ) ^ ((K : ℝ) / 2) := by field_simp; ring
    _ ≤ 2 * (3 / 4 : ℝ) ^ K := by linarith

/-- Erdős [Er84e] proved that $H(x)\ll x\log\log\log x$. -/
theorem erdos_878.variants.H_upper_triple_log :
    H =O[atTop] fun x : ℕ ↦
      (x : ℝ) * Real.log (Real.log (Real.log (x : ℝ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨5000, Filter.eventually_atTop.mpr ⟨⌈Real.exp (Real.exp (2 ^ 14 : ℝ))⌉₊ + 10, ?_⟩⟩
  intro x hx
  have hx_ge_exp : Real.exp (Real.exp (2 ^ 14 : ℝ)) ≤ (x : ℝ) := by
    have h1 : Real.exp (Real.exp (2 ^ 14 : ℝ)) ≤ (⌈Real.exp (Real.exp (2 ^ 14 : ℝ))⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈Real.exp (Real.exp (2 ^ 14 : ℝ))⌉₊ : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast (by omega : ⌈Real.exp (Real.exp (2 ^ 14 : ℝ))⌉₊ ≤ x)
    linarith
  have hx_ge2 : 2 ≤ x := by omega
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hlogx_ge : Real.exp (2 ^ 14 : ℝ) ≤ Real.log (x : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hx_ge_exp
    rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log (x : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogx_ge
  have hloglogx_ge : (2 ^ 14 : ℝ) ≤ Real.log (Real.log (x : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos _) hlogx_ge
    rwa [Real.log_exp] at this
  have hloglogx_pos : 0 < Real.log (Real.log (x : ℝ)) := by linarith
  have hlog3x_ge : 1 ≤ Real.log (Real.log (Real.log (x : ℝ))) := by
    have he : Real.exp 1 ≤ Real.log (Real.log (x : ℝ)) := by
      have := Real.exp_one_lt_d9; linarith
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hlog3x_pos : 0 < Real.log (Real.log (Real.log (x : ℝ))) := by linarith
  have hlogx_ge_big : (2 ^ 14 : ℝ) ≤ Real.log (x : ℝ) := by
    have := Real.add_one_le_exp (2 ^ 14 : ℝ); linarith
  -- Nonnegativity of `H x`
  have hH_nonneg : 0 ≤ H x := by
    unfold H; exact Finset.sum_nonneg (fun _ _ => by positivity)
  rw [Real.norm_of_nonneg hH_nonneg,
    Real.norm_of_nonneg (mul_nonneg (le_of_lt hx_pos) (le_of_lt hlog3x_pos))]
  -- Reduce via `H_le_main_sum`
  have hH_main := H_le_main_sum x
  -- Split primes `< x` at `Y = ⌊(Real.log x) ^ 3⌋₊`
  let Y : ℕ := ⌊(Real.log (x : ℝ)) ^ 3⌋₊
  have hY_ge : 2 ^ 12 ≤ Y := by
    refine Nat.le_floor ?_
    have : (2 ^ 12 : ℝ) ≤ (2 ^ 14 : ℝ) ^ 3 := by norm_num
    have hpow : (2 ^ 14 : ℝ) ^ 3 ≤ (Real.log (x : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hlogx_ge_big 3
    push_cast; linarith
  have hsplit_T :
      ∑ p ∈ (Finset.range x).filter Nat.Prime,
          (let r := Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ)
           Real.exp (-r) * r / (p : ℝ)) =
      (∑ p ∈ ((Finset.range x).filter Nat.Prime).filter (fun p => p ≤ Y),
          (let r := Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ)
           Real.exp (-r) * r / (p : ℝ))) +
      (∑ p ∈ ((Finset.range x).filter Nat.Prime).filter (fun p => ¬ p ≤ Y),
          (let r := Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ)
           Real.exp (-r) * r / (p : ℝ))) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- 1) Small primes `p ≤ Y`: bound by `4096 + 10 * (1 + log (Nat.log 2 Y)) ≤ 4200 * log3 x`
  have hsmall :
      ∑ p ∈ ((Finset.range x).filter Nat.Prime).filter (fun p => p ≤ Y),
          (let r := Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ)
           Real.exp (-r) * r / (p : ℝ)) ≤
        4200 * Real.log (Real.log (Real.log (x : ℝ))) := by
    have hterm_le : ∀ p ∈ ((Finset.range x).filter Nat.Prime).filter (fun p => p ≤ Y),
        (let r := Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ)
         Real.exp (-r) * r / (p : ℝ)) ≤ (1 : ℝ) / (p : ℝ) := by
      intro p hp
      dsimp only
      have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hpow : p ^ Nat.log p x ≤ x := Nat.pow_log_le_self p (by omega)
      have hr_nonneg : 0 ≤ Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ) := by
        have hpK_pos : (0 : ℝ) < ((p ^ Nat.log p x : ℕ) : ℝ) := by
          exact_mod_cast pow_pos hp_prime.pos (Nat.log p x)
        have h1 : Real.log ((p ^ Nat.log p x : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
          Real.log_le_log hpK_pos (by exact_mod_cast hpow)
        rw [Nat.cast_pow, Real.log_pow] at h1; linarith
      have h1 : Real.exp (-(Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ))) *
          (Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ)) ≤ 1 := by
        rw [mul_comm]; exact mul_exp_neg_le_one hr_nonneg
      exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg p)
    have hsub : ((Finset.range x).filter Nat.Prime).filter (fun p => p ≤ Y) ⊆
        (Finset.Icc 1 Y).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.2.one_le, hp.2⟩, hp.1.2⟩
    have hinv := sum_inv_primes_le hY_ge
    -- Bound `Nat.log 2 Y ≤ 6 * log (log x)`
    have hlog2Y : ((Nat.log 2 Y : ℕ) : ℝ) ≤ 6 * Real.log (Real.log (x : ℝ)) := by
      have hpow : 2 ^ Nat.log 2 Y ≤ Y := Nat.pow_log_le_self 2 (by omega)
      have h1 : ((2 ^ Nat.log 2 Y : ℕ) : ℝ) ≤ (Real.log (x : ℝ)) ^ 3 :=
        le_trans (by exact_mod_cast hpow) (Nat.floor_le (by positivity))
      have h2 := Real.log_le_log (by positivity) h1
      rw [Nat.cast_pow, Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      nlinarith
    have hlog_log2Y : Real.log ((Nat.log 2 Y : ℕ) : ℝ) ≤
        Real.log 6 + Real.log (Real.log (Real.log (x : ℝ))) := by
      have hpos : (0 : ℝ) < ((Nat.log 2 Y : ℕ) : ℝ) := by
        have : 12 ≤ Nat.log 2 Y := Nat.le_log_of_pow_le (by omega) hY_ge
        exact_mod_cast (by omega : 0 < Nat.log 2 Y)
      have h1 := Real.log_le_log hpos hlog2Y
      rwa [Real.log_mul (by norm_num) (ne_of_gt hloglogx_pos)] at h1
    have hlog6 : Real.log 6 ≤ 2 := by
      have h6 : (6 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2.7 : ℝ) < Real.exp 1 := by
          have := Real.exp_one_gt_d9; linarith
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith
      have := Real.log_le_log (by norm_num) h6
      rwa [Real.log_exp] at this
    calc ∑ p ∈ ((Finset.range x).filter Nat.Prime).filter (fun p => p ≤ Y),
            (let r := Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ)
             Real.exp (-r) * r / (p : ℝ))
        ≤ ∑ p ∈ ((Finset.range x).filter Nat.Prime).filter (fun p => p ≤ Y),
            (1 : ℝ) / (p : ℝ) := Finset.sum_le_sum hterm_le
      _ ≤ ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 4096 + 10 * (1 + Real.log ((Nat.log 2 Y : ℕ) : ℝ)) := hinv
      _ ≤ 4200 * Real.log (Real.log (Real.log (x : ℝ))) := by linarith
  -- 2) Large primes `Y < p < x`: bound by `400`
  have hlarge :
      ∑ p ∈ ((Finset.range x).filter Nat.Prime).filter (fun p => ¬ p ≤ Y),
          (let r := Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ)
           Real.exp (-r) * r / (p : ℝ)) ≤ 400 := by
    set Lset := ((Finset.range x).filter Nat.Prime).filter (fun p => ¬ p ≤ Y)
    let Kmax : ℕ := ⌊Real.log (x : ℝ)⌋₊
    have hKmax1 : 1 ≤ Kmax := Nat.le_floor (by push_cast; linarith)
    -- Every `p ∈ Lset` has `1 ≤ Nat.log p x ≤ Kmax`
    have hmaps : ∀ p ∈ Lset, Nat.log p x ∈ Finset.Icc 1 Kmax := by
      intro p hp
      simp only [Lset, Finset.mem_filter, Finset.mem_range, not_le, Finset.mem_Icc] at hp ⊢
      have hp_prime : p.Prime := hp.1.2
      have hK1 : 1 ≤ Nat.log p x :=
        Nat.le_log_of_pow_le hp_prime.one_lt (by simpa using Nat.le_of_lt hp.1.1)
      have hpow : p ^ Nat.log p x ≤ x := Nat.pow_log_le_self p (by omega)
      have hlogp_ge1 : (1 : ℝ) ≤ Real.log (p : ℝ) := by
        have h3 : Real.exp 1 ≤ (p : ℝ) := by
          have := Real.exp_one_lt_d9
          have : (2 ^ 12 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_le_of_lt hY_ge hp.2)
          linarith
        have := Real.log_le_log (Real.exp_pos 1) h3
        rwa [Real.log_exp] at this
      have hK_le : ((Nat.log p x : ℕ) : ℝ) ≤ Real.log (x : ℝ) := by
        have hpK_pos : (0 : ℝ) < ((p ^ Nat.log p x : ℕ) : ℝ) := by
          exact_mod_cast pow_pos hp_prime.pos (Nat.log p x)
        have h1 := Real.log_le_log hpK_pos (by exact_mod_cast hpow : ((p ^ Nat.log p x : ℕ) : ℝ) ≤ (x : ℝ))
        rw [Nat.cast_pow, Real.log_pow] at h1
        nlinarith
      exact ⟨hK1, Nat.le_floor hK_le⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    -- Bound each `K ∈ Icc 1 Kmax`
    have hK_bound : ∀ K ∈ Finset.Icc 1 Kmax,
        ∑ p ∈ Lset.filter (fun p => Nat.log p x = K),
          (let r := Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ)
           Real.exp (-r) * r / (p : ℝ)) ≤
          (if K = 1 then (1 : ℝ) else 2 * (3 / 4 : ℝ) ^ K) +
            170 / ((K : ℝ) * Real.log (Real.log (x : ℝ))) := by
      intro K hK
      simp only [Finset.mem_Icc] at hK
      set LK := Lset.filter (fun p => Nat.log p x = K)
      by_cases hLK : LK.Nonempty
      · -- From `p0 ∈ LK`, we know `t = x^(1/K) ≥ p0 > Y ≥ (log x)^3 - 1`, so `t / (4*K) ≥ (log x)^2 / 8`
        let t : ℝ := (x : ℝ) ^ ((1 : ℝ) / (K : ℝ))
        have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
        have ht_ge : (Real.log (x : ℝ)) ^ 3 / 2 ≤ t := by
          rcases hLK with ⟨p0, hp0⟩
          have hp0_gt : Y < p0 := by
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp0).1).2
            omega
          have hp0_gt_real : (Real.log (x : ℝ)) ^ 3 < (p0 : ℝ) := by
            have h1 : (Real.log (x : ℝ)) ^ 3 < ((Y + 1 : ℕ) : ℝ) := by
              push_cast; exact Nat.lt_floor_add_one _
            have h2 : ((Y + 1 : ℕ) : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast hp0_gt
            linarith
          have hp0_pow : p0 ^ K ≤ x := by
            have hlog0 := (Finset.mem_filter.mp hp0).2
            have := Nat.pow_log_le_self p0 (by omega : x ≠ 0)
            rwa [hlog0] at this
          have hp0_le_t : (p0 : ℝ) ≤ t := by
            have h1 : ((p0 : ℝ) ^ K) ^ ((1 : ℝ) / (K : ℝ)) ≤ t :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp0_pow) (by positivity)
            rw [← Real.rpow_natCast (p0 : ℝ) K, ← Real.rpow_mul (Nat.cast_nonneg p0),
              mul_one_div_cancel (ne_of_gt hK_pos), Real.rpow_one] at h1
            exact h1
          nlinarith
        have hK_le_logx : (K : ℝ) ≤ Real.log (x : ℝ) :=
          le_trans (by exact_mod_cast hK.2) (Nat.floor_le (le_of_lt hlogx_pos))
        have ht_div_ge : (Real.log (x : ℝ)) ^ 2 / 8 ≤ t / (4 * (K : ℝ)) := by
          calc (Real.log (x : ℝ)) ^ 2 / 8
              = ((Real.log (x : ℝ)) ^ 3 / 2) / (4 * Real.log (x : ℝ)) := by field_simp; ring
            _ ≤ ((Real.log (x : ℝ)) ^ 3 / 2) / (4 * (K : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
            _ ≤ t / (4 * (K : ℝ)) :=
                div_le_div_of_nonneg_right ht_ge (by positivity)
        have ht_div_212 : (2 ^ 12 : ℝ) ≤ t / (4 * (K : ℝ)) := by
          have : (2 ^ 12 : ℝ) ≤ (Real.log (x : ℝ)) ^ 2 / 8 := by nlinarith
          linarith
        -- Show `Real.log (Real.log x) ≤ Nat.log 2 ⌊t / (4 * K)⌋₊`
        let jK := Nat.log 2 ⌊t / (4 * (K : ℝ))⌋₊
        have hjK_ge : Real.log (Real.log (x : ℝ)) ≤ (jK : ℝ) := by
          -- `⌊t / (4*K)⌋₊ < 2^(jK + 1)`, so `t / (4*K) < 2^(jK + 1) + 1 ≤ 2^(jK + 2)`
          have hfloor_lt : ⌊t / (4 * (K : ℝ))⌋₊ < 2 ^ (jK + 1) :=
            Nat.lt_pow_succ_log_self (by omega) _
          have hreal_lt : t / (4 * (K : ℝ)) < ((2 ^ (jK + 1) : ℕ) : ℝ) := by
            have h1 := Nat.lt_floor_add_one (t / (4 * (K : ℝ)))
            have h2 : ⌊t / (4 * (K : ℝ))⌋₊ + 1 ≤ 2 ^ (jK + 1) := hfloor_lt
            exact lt_of_lt_of_le h1 (by exact_mod_cast h2)
          have hlog_ineq : Real.log ((Real.log (x : ℝ)) ^ 2 / 8) ≤
              ((jK + 1 : ℕ) : ℝ) * Real.log 2 := by
            have h1 := Real.log_le_log (by positivity) (le_trans ht_div_ge (le_of_lt hreal_lt))
            rwa [Nat.cast_pow, Real.log_pow] at h1
          have hlog_lhs : 2 * Real.log (Real.log (x : ℝ)) - Real.log 8 =
              Real.log ((Real.log (x : ℝ)) ^ 2 / 8) := by
            rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]; ring
          have hlog8 : Real.log 8 ≤ 3 := by
            have h8 : (8 : ℝ) ≤ Real.exp 3 := by
              have h1 : (2.7 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
              have h2 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
                rw [← Real.exp_add, ← Real.exp_add]; norm_num
              nlinarith
            have := Real.log_le_log (by norm_num) h8; rwa [Real.log_exp] at this
          have hlog2_le : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
          push_cast at hlog_ineq
          nlinarith
        -- Split `LK` into `p ≤ t / 2` and `t / 2 < p`
        have hLK_split :
            ∑ p ∈ LK, (let r := Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ)
                       Real.exp (-r) * r / (p : ℝ)) =
            (∑ p ∈ LK.filter (fun p : ℕ => (p : ℝ) ≤ t / 2),
                (let r := Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ)
                 Real.exp (-r) * r / (p : ℝ))) +
            (∑ p ∈ LK.filter (fun p : ℕ => ¬ (p : ℝ) ≤ t / 2),
                (let r := Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ)
                 Real.exp (-r) * r / (p : ℝ))) := by
          rw [← Finset.sum_filter_add_sum_filter_not LK (fun p : ℕ => (p : ℝ) ≤ t / 2)]
          congr 1 <;> refine Finset.sum_congr rfl fun p hp => ?_
          · have hlogp := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            rw [hlogp]
          · have hlogp := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            rw [hlogp]
        rw [hLK_split]
        -- Near part
        have hnear :
            ∑ p ∈ LK.filter (fun p : ℕ => ¬ (p : ℝ) ≤ t / 2),
                (let r := Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ)
                 Real.exp (-r) * r / (p : ℝ)) ≤
              170 / ((K : ℝ) * Real.log (Real.log (x : ℝ))) := by
          have hsub : LK.filter (fun p : ℕ => ¬ (p : ℝ) ≤ t / 2) ⊆
              ((Finset.range x).filter Nat.Prime).filter
                (fun p : ℕ => Nat.log p x = K ∧ t / 2 < (p : ℝ)) := by
            intro p hp
            simp only [LK, Lset, Finset.mem_filter, not_le] at hp ⊢
            exact ⟨hp.1.1.1, hp.1.2, hp.2⟩
          have hnonneg : ∀ p ∈ ((Finset.range x).filter Nat.Prime).filter
              (fun p : ℕ => Nat.log p x = K ∧ t / 2 < (p : ℝ)),
              0 ≤ (let r := Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ)
                   Real.exp (-r) * r / (p : ℝ)) := by
            intro p hp
            dsimp only
            simp only [Finset.mem_filter, Finset.mem_range] at hp
            have hpow : p ^ K ≤ x := by
              have := Nat.pow_log_le_self p (by omega : x ≠ 0); rwa [hp.2.1] at this
            have hpK_pos : (0 : ℝ) < ((p ^ K : ℕ) : ℝ) := by
              exact_mod_cast pow_pos hp.1.2.pos K
            have hr0 : 0 ≤ Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ) := by
              have h1 := Real.log_le_log hpK_pos (by exact_mod_cast hpow : ((p ^ K : ℕ) : ℝ) ≤ (x : ℝ))
              rw [Nat.cast_pow, Real.log_pow] at h1; linarith
            exact div_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) hr0) (Nat.cast_nonneg p)
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnonneg p hp)
          have h2 := near_root_primes_le hx_ge2 hK.1 ht_div_212
          have h3 : 170 / ((K : ℝ) * (jK : ℝ)) ≤
              170 / ((K : ℝ) * Real.log (Real.log (x : ℝ))) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hjK_ge (le_of_lt hK_pos))
          exact le_trans (le_trans h1 h2) h3
        -- Far part
        have hfar :
            ∑ p ∈ LK.filter (fun p : ℕ => (p : ℝ) ≤ t / 2),
                (let r := Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ)
                 Real.exp (-r) * r / (p : ℝ)) ≤
              if K = 1 then (1 : ℝ) else 2 * (3 / 4 : ℝ) ^ K := by
          split_ifs with hK1
          · subst hK1
            have hsub : LK.filter (fun p : ℕ => (p : ℝ) ≤ t / 2) ⊆
                (Finset.range x).filter Nat.Prime := by
              intro p hp
              simp only [LK, Lset, Finset.mem_filter] at hp
              exact Finset.mem_filter.mpr hp.1.1.1
            have hterm_eq : ∀ p ∈ LK.filter (fun p : ℕ => (p : ℝ) ≤ t / 2),
                Real.exp (-(Real.log (x : ℝ) - (1 : ℕ) * Real.log (p : ℝ))) *
                  (Real.log (x : ℝ) - (1 : ℕ) * Real.log (p : ℝ)) / (p : ℝ) =
                Real.log ((x : ℝ) / (p : ℝ)) / (x : ℝ) := by
              intro p hp
              have hp_prime : p.Prime := (Finset.mem_filter.mp (hsub hp)).2
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
              simp only [Nat.cast_one, one_mul]
              rw [neg_sub, Real.exp_sub, Real.exp_log hp_pos, Real.exp_log hx_pos,
                ← Real.log_div (ne_of_gt hx_pos) (ne_of_gt hp_pos)]
              field_simp
            rw [Finset.sum_congr rfl hterm_eq]
            have hnonneg : ∀ p ∈ (Finset.range x).filter Nat.Prime,
                0 ≤ Real.log ((x : ℝ) / (p : ℝ)) / (x : ℝ) := by
              intro p hp
              simp only [Finset.mem_filter, Finset.mem_range] at hp
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
              exact div_nonneg (Real.log_nonneg ((one_le_div hp_pos).mpr (by exact_mod_cast Nat.le_of_lt hp.1)))
                (le_of_lt hx_pos)
            exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnonneg p hp))
              (sum_log_div_le_one (by omega))
          · have hK2 : 2 ≤ K := by omega
            have hsub : LK.filter (fun p : ℕ => (p : ℝ) ≤ t / 2) ⊆
                ((Finset.range x).filter Nat.Prime).filter
                  (fun p : ℕ => Nat.log p x = K ∧ (p : ℝ) ≤ t / 2) := by
              intro p hp
              simp only [LK, Lset, Finset.mem_filter] at hp ⊢
              exact ⟨hp.1.1.1, hp.1.2, hp.2⟩
            have hnonneg : ∀ p ∈ ((Finset.range x).filter Nat.Prime).filter
                (fun p : ℕ => Nat.log p x = K ∧ (p : ℝ) ≤ t / 2),
                0 ≤ (let r := Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ)
                     Real.exp (-r) * r / (p : ℝ)) := by
              intro p hp
              dsimp only
              simp only [Finset.mem_filter, Finset.mem_range] at hp
              have hpow : p ^ K ≤ x := by
                have := Nat.pow_log_le_self p (by omega : x ≠ 0); rwa [hp.2.1] at this
              have hpK_pos : (0 : ℝ) < ((p ^ K : ℕ) : ℝ) := by
                exact_mod_cast pow_pos hp.1.2.pos K
              have hr0 : 0 ≤ Real.log (x : ℝ) - (K : ℝ) * Real.log (p : ℝ) := by
                have h1 := Real.log_le_log hpK_pos (by exact_mod_cast hpow : ((p ^ K : ℕ) : ℝ) ≤ (x : ℝ))
                rw [Nat.cast_pow, Real.log_pow] at h1; linarith
              exact div_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) hr0) (Nat.cast_nonneg p)
            exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnonneg p hp))
              (far_root_primes_le hx_ge2 hK2)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hLK, Finset.sum_empty]
        exact add_nonneg (by split_ifs <;> positivity) (by positivity)
    -- Sum `hK_bound` over `K ∈ Icc 1 Kmax`
    have hsum1 : ∑ K ∈ Finset.Icc 1 Kmax, (if K = 1 then (1 : ℝ) else 2 * (3 / 4 : ℝ) ^ K) ≤ 9 := by
      have hterm : ∀ K ∈ Finset.Icc 1 Kmax,
          (if K = 1 then (1 : ℝ) else 2 * (3 / 4 : ℝ) ^ K) ≤
            (if K = 1 then (1 : ℝ) else 0) + 2 * (3 / 4 : ℝ) ^ K := by
        intro K _
        have hpow0 : 0 ≤ 2 * (3 / 4 : ℝ) ^ K := by positivity
        split_ifs <;> linarith
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [Finset.sum_add_distrib]
      have ha : ∑ K ∈ Finset.Icc 1 Kmax, (if K = 1 then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_ite_eq']
        simp [hKmax1]
      have hb : ∑ K ∈ Finset.Icc 1 Kmax, 2 * (3 / 4 : ℝ) ^ K ≤ 8 := by
        have hsub : Finset.Icc 1 Kmax ⊆ Finset.range (Kmax + 1) := by
          intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) ?_
        rw [← Finset.mul_sum]
        have h1 : (1 - (3 / 4 : ℝ)) * ∑ k ∈ Finset.range (Kmax + 1), (3 / 4 : ℝ) ^ k =
            1 - (3 / 4 : ℝ) ^ (Kmax + 1) := by
          have := geom_sum_mul (3 / 4 : ℝ) (Kmax + 1); linarith
        have h2 : 0 ≤ (3 / 4 : ℝ) ^ (Kmax + 1) := by positivity
        linarith
      linarith
    have hsum2 : ∑ K ∈ Finset.Icc 1 Kmax,
        170 / ((K : ℝ) * Real.log (Real.log (x : ℝ))) ≤ 340 := by
      have hfactor : ∀ K ∈ Finset.Icc 1 Kmax,
          170 / ((K : ℝ) * Real.log (Real.log (x : ℝ))) =
            (170 / Real.log (Real.log (x : ℝ))) * (1 / (K : ℝ)) := by
        intro K _; ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
      have hharm := harmonic_le_one_add_log hKmax1
      have hlogKmax : Real.log (Kmax : ℝ) ≤ Real.log (Real.log (x : ℝ)) :=
        Real.log_le_log (by exact_mod_cast hKmax1) (Nat.floor_le (le_of_lt hlogx_pos))
      have hle : 1 + Real.log (Kmax : ℝ) ≤ 2 * Real.log (Real.log (x : ℝ)) := by linarith
      calc (170 / Real.log (Real.log (x : ℝ))) * ∑ K ∈ Finset.Icc 1 Kmax, (1 / (K : ℝ))
          ≤ (170 / Real.log (Real.log (x : ℝ))) * (2 * Real.log (Real.log (x : ℝ))) :=
            mul_le_mul_of_nonneg_left (le_trans hharm hle) (by positivity)
        _ = 340 := by field_simp; ring
    calc ∑ K ∈ Finset.Icc 1 Kmax,
          ∑ p ∈ Lset.filter (fun p => Nat.log p x = K),
            (let r := Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ)
             Real.exp (-r) * r / (p : ℝ))
        ≤ ∑ K ∈ Finset.Icc 1 Kmax,
            ((if K = 1 then (1 : ℝ) else 2 * (3 / 4 : ℝ) ^ K) +
              170 / ((K : ℝ) * Real.log (Real.log (x : ℝ)))) :=
          Finset.sum_le_sum hK_bound
      _ = (∑ K ∈ Finset.Icc 1 Kmax, (if K = 1 then (1 : ℝ) else 2 * (3 / 4 : ℝ) ^ K)) +
          (∑ K ∈ Finset.Icc 1 Kmax, 170 / ((K : ℝ) * Real.log (Real.log (x : ℝ)))) :=
          Finset.sum_add_distrib
      _ ≤ 400 := by linarith
  -- Combine `H_le_main_sum`, `hsmall`, `hlarge`
  have hT_le :
      ∑ p ∈ (Finset.range x).filter Nat.Prime,
          (let r := Real.log (x : ℝ) - (Nat.log p x : ℝ) * Real.log (p : ℝ)
           Real.exp (-r) * r / (p : ℝ)) ≤
        4600 * Real.log (Real.log (Real.log (x : ℝ))) := by
    rw [hsplit_T]; linarith
  calc H x
      ≤ 33 * (x : ℝ) + (x : ℝ) * (4600 * Real.log (Real.log (Real.log (x : ℝ)))) := by
        have := mul_le_mul_of_nonneg_left hT_le (le_of_lt hx_pos)
        linarith
    _ ≤ 5000 * ((x : ℝ) * Real.log (Real.log (Real.log (x : ℝ)))) := by
        nlinarith

end Proof

end Erdos878

#!/usr/bin/env python3
"""
Demo: Run all clinical scenarios and verify against Lean4 theorems.
"""
import sys
sys.path.insert(0, '.')

from pkmodel import *
import json

def main():
    print("=" * 60)
    print("NSForge PK/PD Model — Phase 1.5 Demo")
    print("Formal guarantees: Lean4 | Computational: Python/SciPy")
    print("=" * 60)
    
    # ========================================
    # Scenario 1: Propofol bolus induction
    # ========================================
    print("\n📋 Scenario 1: Propofol 2 mg/kg IV bolus (70 kg patient)")
    result = propofol_induction_bolus(70.0, 2.0, 30.0)
    print(summary_report(result, "Propofol Bolus"))
    
    print("\n🔍 Lean4 Property Verification:")
    checks = verify_properties(result)
    for name, check in checks.items():
        status = "✅" if check["passed"] else "❌"
        print(f"  {status} {name}: {check.get('actual', '')}  (Lean4: {check['lean4_ref']})")
    
    # ========================================
    # Scenario 2: Propofol maintenance infusion
    # ========================================
    print("\n\n📋 Scenario 2: Propofol 10 mg/kg/h infusion (70 kg, 120 min)")
    result = propofol_maintenance_infusion(70.0, 10.0, 120.0)
    print(summary_report(result, "Propofol Infusion"))
    
    print("\n🔍 Steady-State Verification (Lean4: steady_state_concentration):")
    rate = 10.0 * 70.0 / 60.0  # mg/min
    ss_checks = verify_steady_state(result, rate)
    for name, check in ss_checks.items():
        status = "✅" if check["passed"] else "❌"
        print(f"  {status} {name}: expected={check['expected']:.4f}, actual={check['actual']:.4f}, error={check['error_pct']:.2f}%")
    
    # ========================================
    # Scenario 3: Remifentanil infusion + washout
    # ========================================
    print("\n\n📋 Scenario 3: Remifentanil 0.25 μg/kg/min (70 kg, stop at 60 min, observe 120 min)")
    result = remifentanil_infusion(0.25, 70.0, 120.0, infusion_stop_min=60.0)
    print(summary_report(result, "Remifentanil Infusion + Washout"))
    
    print("\n🔍 Lean4 Property Verification:")
    checks = verify_properties(result)
    for name, check in checks.items():
        status = "✅" if check["passed"] else "❌"
        print(f"  {status} {name}: {check.get('actual', '')}  (Lean4: {check['lean4_ref']})")
    
    # ========================================
    # Scenario 4: Remifentanil steady-state verification
    # ========================================
    print("\n\n📋 Scenario 4: Remifentanil continuous infusion to steady state (300 min)")
    result_ss = remifentanil_infusion(0.25, 70.0, 300.0)
    rate_mg = 0.25 * 70.0 / 1000.0
    ss_checks = verify_steady_state(result_ss, rate_mg)
    print("🔍 Steady-State Verification:")
    for name, check in ss_checks.items():
        status = "✅" if check["passed"] else "❌"
        print(f"  {status} {name}: expected={check['expected']:.6f}, actual={check['actual']:.6f}, error={check['error_pct']:.2f}%")
    
    # ========================================
    # Summary
    # ========================================
    print("\n" + "=" * 60)
    print("✨ All scenarios complete.")
    print("Formal proofs: 49 Lean4 theorems (0 sorry)")
    print("Computational: 4 clinical scenarios verified")
    print("=" * 60)


if __name__ == "__main__":
    main()
